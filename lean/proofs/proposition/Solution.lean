-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.Games.PyranimCollisionLimits

open D5.S3.Combinatorics.Games

private def chipEquiv (n : ℕ) : PyranimCollision.Interval n ≃ Pyranim.Interval n where
  toFun c := ⟨c.left, c.right, c.left_pos, c.left_le_right, c.right_le_width⟩
  invFun c := ⟨c.left, c.right, c.left_pos, c.left_le_right, c.right_le_width⟩
  left_inv c := by
    cases c
    rfl
  right_inv c := by
    cases c
    rfl

private def positionEquiv (n : ℕ) : PyranimCollision.Stable n ≃ Pyranim.Stable n where
  toFun I :=
    ⟨{c | (chipEquiv n).symm c ∈ I.val}, fun larger smaller hle hmem =>
      I.property (show (chipEquiv n).symm smaller ≤ (chipEquiv n).symm larger from hle) hmem⟩
  invFun I :=
    ⟨{c | chipEquiv n c ∈ I.val}, fun larger smaller hle hmem =>
      I.property (show chipEquiv n smaller ≤ chipEquiv n larger from hle) hmem⟩
  left_inv I := by
    apply Subtype.ext
    apply Set.ext
    intro c
    change (chipEquiv n).symm (chipEquiv n c) ∈ I.val ↔ c ∈ I.val
    rw [(chipEquiv n).symm_apply_apply]
  right_inv I := by
    apply Subtype.ext
    apply Set.ext
    intro c
    change chipEquiv n ((chipEquiv n).symm c) ∈ I.val ↔ c ∈ I.val
    rw [(chipEquiv n).apply_symm_apply]

private theorem chip_mem_iff {n : ℕ} (I : PyranimCollision.Stable n)
    (c : PyranimCollision.Interval n) :
    chipEquiv n c ∈ (positionEquiv n I).val ↔ c ∈ I.val := by
  unfold positionEquiv
  change (chipEquiv n).symm (chipEquiv n c) ∈ I.val ↔ c ∈ I.val
  rw [(chipEquiv n).symm_apply_apply]

private theorem exists_chip_iff {n : ℕ} (I : PyranimCollision.Stable n)
    (p : Pyranim.Interval n → Prop) :
    (∃ u ∈ (positionEquiv n I).val, p u) ↔ ∃ c ∈ I.val, p (chipEquiv n c) := by
  constructor
  · rintro ⟨u, hu, hp⟩
    obtain ⟨c, rfl⟩ := (chipEquiv n).surjective u
    exact ⟨c, (chip_mem_iff I c).mp hu, hp⟩
  · rintro ⟨c, hc, hp⟩
    exact ⟨chipEquiv n c, (chip_mem_iff I c).mpr hc, hp⟩

private theorem visible_iff {n : ℕ} (I : PyranimCollision.Stable n)
    (c : PyranimCollision.Interval n) :
    Pyranim.Visible (positionEquiv n I) (chipEquiv n c) ↔ PyranimCollision.Visible I c := by
  unfold Pyranim.Visible PyranimCollision.Visible
  rw [chip_mem_iff I c, exists_chip_iff I (Pyranim.LeftAbove (chipEquiv n c)),
    exists_chip_iff I (Pyranim.RightAbove (chipEquiv n c))]

private theorem removeChip_eq {n : ℕ} (I : PyranimCollision.Stable n)
    (c : PyranimCollision.Interval n) :
    positionEquiv n (PyranimCollision.removeChip I c) =
      Pyranim.removeChip (positionEquiv n I) (chipEquiv n c) := by
  apply Subtype.ext
  apply Set.ext
  intro u
  obtain ⟨d, rfl⟩ := (chipEquiv n).surjective u
  rw [chip_mem_iff (PyranimCollision.removeChip I c) d]
  change (d ∈ I.val ∧ ¬ c ≤ d) ↔
    (chipEquiv n d ∈ (positionEquiv n I).val ∧ ¬ chipEquiv n c ≤ chipEquiv n d)
  rw [chip_mem_iff]

private theorem legalOption_iff {n : ℕ} (I J : PyranimCollision.Stable n) :
    Pyranim.LegalOption (positionEquiv n I) (positionEquiv n J) ↔ PyranimCollision.LegalOption I J := by
  constructor
  · rintro ⟨u, hu, hJ⟩
    obtain ⟨c, rfl⟩ := (chipEquiv n).surjective u
    exact ⟨c, (visible_iff I c).mp hu,
      (positionEquiv n).injective (hJ.trans (removeChip_eq I c).symm)⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨chipEquiv n c, (visible_iff I c).mpr hc, removeChip_eq I c⟩

private def restrictEquiv {α β : Type*} {p : α → Prop} {q : β → Prop}
    (e : α ≃ β) (h : ∀ a, q (e a) ↔ p a) : Subtype p ≃ Subtype q where
  toFun a := ⟨e a.val, (h a.val).mpr a.property⟩
  invFun b := ⟨e.symm b.val, (h (e.symm b.val)).mp (by
    rw [e.apply_symm_apply]
    exact b.property)⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.val)
  right_inv b := Subtype.ext (e.apply_symm_apply b.val)

private def optionEquiv {n : ℕ} (I : PyranimCollision.Stable n) :
    PyranimCollision.Options I ≃ Pyranim.Options (positionEquiv n I) :=
  restrictEquiv (positionEquiv n) (legalOption_iff I)

private theorem optionEquiv_symm_val {n : ℕ} (I : PyranimCollision.Stable n)
    (a : Pyranim.Options (positionEquiv n I)) :
    positionEquiv n ((optionEquiv I).symm a).val = a.val :=
  (positionEquiv n).apply_symm_apply a.val

private theorem gameIso_transport {n : ℕ} (I J : PyranimCollision.Stable n) :
    Pyranim.GameIso (positionEquiv n I) (positionEquiv n J) ↔ PyranimCollision.GameIso I J := by
  induction I using (PyranimCollision.legalOption_wellFounded n).induction generalizing J with
  | h I ih =>
    rw [Pyranim.gameIso_iff, PyranimCollision.gameIso_iff]
    constructor
    · rintro ⟨e, he⟩
      refine ⟨(optionEquiv I).trans (e.trans (optionEquiv J).symm), ?_⟩
      intro a
      change PyranimCollision.GameIso a.val ((optionEquiv J).symm (e (optionEquiv I a))).val
      apply (ih a.val a.property _).mp
      rw [optionEquiv_symm_val]
      exact he (optionEquiv I a)
    · rintro ⟨e, he⟩
      refine ⟨(optionEquiv I).symm.trans (e.trans (optionEquiv J)), ?_⟩
      intro a
      let a' := (optionEquiv I).symm a
      change Pyranim.GameIso a.val (positionEquiv n (e a').val)
      have h := (ih a'.val a'.property (e a').val).mpr (he a')
      change Pyranim.GameIso (positionEquiv n ((optionEquiv I).symm a).val)
        (positionEquiv n (e a').val) at h
      rw [optionEquiv_symm_val] at h
      exact h

private def orderedPairsEquiv (n : ℕ) :
    PyranimCollision.Stable n × PyranimCollision.Stable n ≃ Pyranim.Stable n × Pyranim.Stable n :=
  Equiv.prodCongr (positionEquiv n) (positionEquiv n)

private def collisionPairsEquiv (n : ℕ) : PyranimCollision.CollisionPairs n ≃ Pyranim.CollisionPairs n :=
  restrictEquiv (orderedPairsEquiv n) (fun p => gameIso_transport p.1 p.2)

private theorem distinct_iff {n : ℕ} (I J : PyranimCollision.Stable n) :
    positionEquiv n I ≠ positionEquiv n J ↔ I ≠ J := by
  constructor
  · intro h hIJ
    exact h (congrArg (fun X => positionEquiv n X) hIJ)
  · intro h hIJ
    exact h ((positionEquiv n).injective hIJ)

private theorem collisionProbability_eq :
    PyranimCollision.collisionProbability = Pyranim.collisionProbability := by
  funext n
  unfold PyranimCollision.collisionProbability Pyranim.collisionProbability
  rw [Nat.card_congr (collisionPairsEquiv n), Nat.card_congr (positionEquiv n)]

private theorem distinctCollisionProbability_eq :
    PyranimCollision.distinctCollisionProbability = Pyranim.distinctCollisionProbability := by
  funext n
  let distinctPairsEquiv : PyranimCollision.DistinctPairs n ≃ Pyranim.DistinctPairs n :=
    restrictEquiv (orderedPairsEquiv n) (fun p => distinct_iff p.1 p.2)
  let distinctCollisionPairsEquiv :
      PyranimCollision.DistinctCollisionPairs n ≃ Pyranim.DistinctCollisionPairs n :=
    restrictEquiv (collisionPairsEquiv n) (fun p => distinct_iff p.val.1 p.val.2)
  unfold PyranimCollision.distinctCollisionProbability Pyranim.distinctCollisionProbability
  rw [Nat.card_congr distinctCollisionPairsEquiv, Nat.card_congr distinctPairsEquiv]

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  rw [collisionProbability_eq, distinctCollisionProbability_eq]
  exact D5.S3.Combinatorics.Games.Pyranim.result
