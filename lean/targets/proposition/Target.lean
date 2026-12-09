import Mathlib

open Filter Topology

/-- A chip is a nonempty interval in the base row of a width `n` pyramid. -/
@[ext]
structure PyranimCollision.Interval (n : ℕ) where
  left : ℕ
  right : ℕ
  left_pos : 0 < left
  left_le_right : left ≤ right
  right_le_width : right ≤ n

instance PyranimCollision.instPartialOrder {n : ℕ} : PartialOrder (PyranimCollision.Interval n) where
  le a b := b.left ≤ a.left ∧ a.right ≤ b.right
  le_refl a := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ hab hbc := ⟨hbc.1.trans hab.1, hab.2.trans hbc.2⟩
  le_antisymm _ _ hab hba :=
    PyranimCollision.Interval.ext (Nat.le_antisymm hba.1 hab.1)
      (Nat.le_antisymm hab.2 hba.2)

/-- All stable positions, including the empty position and positions with gaps. -/
abbrev PyranimCollision.Stable (n : ℕ) :=
  {s : Set (PyranimCollision.Interval n) // IsLowerSet s}

variable {n m : ℕ}

/-- Removing a chip also removes every surviving interval that contains it. -/
def PyranimCollision.removeChip (I : PyranimCollision.Stable n)
    (c : PyranimCollision.Interval n) : PyranimCollision.Stable n :=
  ⟨{b | b ∈ I.val ∧ ¬ c ≤ b}, fun _ _ hab hb =>
    ⟨I.property hab hb.1, fun ha => hb.2 (ha.trans hab)⟩⟩

def PyranimCollision.LeftAbove (c u : PyranimCollision.Interval n) : Prop :=
  u.left + 1 = c.left ∧ u.right = c.right

def PyranimCollision.RightAbove (c u : PyranimCollision.Interval n) : Prop :=
  u.left = c.left ∧ c.right + 1 = u.right

def PyranimCollision.Visible (I : PyranimCollision.Stable n) (c : PyranimCollision.Interval n) : Prop :=
  c ∈ I.val ∧ ¬ ((∃ u ∈ I.val, PyranimCollision.LeftAbove c u) ∧
    (∃ u ∈ I.val, PyranimCollision.RightAbove c u))

def PyranimCollision.LegalOption (I J : PyranimCollision.Stable n) : Prop :=
  ∃ c, PyranimCollision.Visible I c ∧ J = PyranimCollision.removeChip I c

abbrev PyranimCollision.Options (I : PyranimCollision.Stable n) :=
  {J : PyranimCollision.Stable n // PyranimCollision.LegalOption I J}

instance PyranimCollision.instFinite : Finite (PyranimCollision.Interval n) :=
  Finite.of_injective
    (fun c => ((⟨c.left, Nat.lt_succ_of_le (c.left_le_right.trans c.right_le_width)⟩,
      ⟨c.right, Nat.lt_succ_of_le c.right_le_width⟩) : Fin (n + 1) × Fin (n + 1)))
    (fun _ _ h =>
      PyranimCollision.Interval.ext (congrArg (fun p => p.1.val) h)
        (congrArg (fun p => p.2.val) h))

noncomputable def PyranimCollision.chipCount (I : PyranimCollision.Stable n) : ℕ := by
  classical
  letI := Fintype.ofFinite (PyranimCollision.Interval n)
  exact I.val.toFinset.card

theorem PyranimCollision.chipCount_lt_of_option {I J : PyranimCollision.Stable n}
    (h : PyranimCollision.LegalOption I J) :
    PyranimCollision.chipCount J < PyranimCollision.chipCount I := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  have hsub : (PyranimCollision.removeChip I c).val ⊂ I.val :=
    ⟨fun _ hb => hb.1, fun h => (h hc.1).2 le_rfl⟩
  apply Finset.card_lt_card
  simpa only [Set.toFinset_ssubset_toFinset] using hsub

theorem PyranimCollision.legalOption_wellFounded (n : ℕ) :
    WellFounded (fun J I : PyranimCollision.Stable n => PyranimCollision.LegalOption I J) :=
  (measure PyranimCollision.chipCount).wf.mono (fun _ _ h => PyranimCollision.chipCount_lt_of_option h)

/-- Game isomorphism matches the actual successors by a recursive bijection. -/
noncomputable def PyranimCollision.GameIso (I : PyranimCollision.Stable n)
    (J : PyranimCollision.Stable m) : Prop :=
  ∃ e : PyranimCollision.Options I ≃ PyranimCollision.Options J,
    ∀ a : PyranimCollision.Options I, PyranimCollision.GameIso a.val (e a).val
termination_by PyranimCollision.chipCount I
decreasing_by exact PyranimCollision.chipCount_lt_of_option a.property

theorem PyranimCollision.gameIso_iff (I : PyranimCollision.Stable n) (J : PyranimCollision.Stable m) :
    PyranimCollision.GameIso I J ↔ ∃ e : PyranimCollision.Options I ≃ PyranimCollision.Options J,
      ∀ a : PyranimCollision.Options I, PyranimCollision.GameIso a.val (e a).val := by
  rw [PyranimCollision.GameIso]

abbrev PyranimCollision.CollisionPairs (n : ℕ) :=
  {p : PyranimCollision.Stable n × PyranimCollision.Stable n // PyranimCollision.GameIso p.1 p.2}

abbrev PyranimCollision.DistinctPairs (n : ℕ) :=
  {p : PyranimCollision.Stable n × PyranimCollision.Stable n // p.1 ≠ p.2}

abbrev PyranimCollision.DistinctCollisionPairs (n : ℕ) :=
  {p : PyranimCollision.CollisionPairs n // p.val.1 ≠ p.val.2}

noncomputable def PyranimCollision.collisionProbability (n : ℕ) : ℝ :=
  (Nat.card (PyranimCollision.CollisionPairs n) : ℝ) / (Nat.card (PyranimCollision.Stable n) : ℝ) ^ 2

noncomputable def PyranimCollision.distinctCollisionProbability (n : ℕ) : ℝ :=
  (Nat.card (PyranimCollision.DistinctCollisionPairs n) : ℝ) /
    (Nat.card (PyranimCollision.DistinctPairs n) : ℝ)

/-- The two limits of Section 5.3, item 4, for each uniform sampling convention. -/
def wishpool_target_prop : Prop :=
  Tendsto (fun n : ℕ => PyranimCollision.collisionProbability n ^ ((n : ℝ)⁻¹)) atTop (𝓝 1) ∧
  Tendsto PyranimCollision.collisionProbability atTop (𝓝 0) ∧
  Tendsto (fun n : ℕ => PyranimCollision.distinctCollisionProbability n ^ ((n : ℝ)⁻¹))
    atTop (𝓝 1) ∧
  Tendsto PyranimCollision.distinctCollisionProbability atTop (𝓝 0)
