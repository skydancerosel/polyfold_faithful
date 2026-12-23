import GWMemoir.P1Hd5
import GWMemoir.NTCentre

/-!
# Twists for the nodal domains

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definitions 1.4 and 3.9.
The lifting lemmas on the components are put together to a twist of the nodal surface.

* `p1hd_isRot_iff`, **`p1hd_isCompact_rot`**: the triples of rotations are the positive orthonormal
  frames, a compact set.
* **`p1hd_ghost_rot`**: on a component of degree zero the lift is a family of rotations followed by
  one Möbius map, equal to it near one nodal point and constant near the others.
* **`p1hd_twist_two`**: a map on two spheres joined at a node, of degree one on the first and zero
  on the second sphere, which is the Möbius map `M_{c₀}` near the node on the first and constant
  near the node on the second sphere, is `A · p1NFold` for a twist `A`.
* **`p1hd_twist_tree2`**: the same for `sphTree2`; `P1hdTw.forget`: forgetting marked points.
* `p1hdTree`: a twist of a tree of spheres from its components; **`p1hd_twist_chain`**: the same
  statement for the chain of three spheres.

In both cases the values of the twist are `c₀ ρ` or `ρ c₀` with `ρ` a rotation; they lie in a
compact set which depends only on `c₀` (`p1hd_isCompact_mul`).
-/

set_option maxSynthPendingDepth 3

open scoped ContDiff Topology Manifold
open Set Function Filter Metric MeasureTheory

noncomputable section

namespace GWMemoir

/-- **The lift on a component of degree zero** by rotations and one Möbius map `M_{c₀}`:
`u(y) = M_{ρ(y)}(M_{c₀}(e₂))`, `ρ` the identity near `p` and constant near the points of `F`. -/
theorem p1hd_ghost_rot {u : S2 → S2} (hu : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ u)
    (h0 : sphere3.area omS2 u (pt 0) = 0) {c₀ : p1Conf3} {p : S2}
    (hp : ∀ᶠ y in 𝓝 p, u y = p1Mob c₀ (pt 2)) (F : Finset S2)
    (hF : ∀ q ∈ F, ∀ᶠ y in 𝓝 q, u y = u q) :
    ∃ ρ : S2 → p1Conf3, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ ρ ∧ (∀ y, P1hdIsRot (ρ y)) ∧
      (∀ y, p1Mob (p1hdMul (ρ y) c₀) (pt 2) = u y) ∧ (∀ᶠ y in 𝓝 p, ρ y = p1Std) ∧
      ∀ q ∈ F, ∀ᶠ y in 𝓝 q, ρ y = ρ q := by
  classical
  choose R hR hRq using fun q : S2 => p1hd_exists_rot (pt 2) (u q)
  have hloc : ∀ q ∈ insert p F, ∀ᶠ y in 𝓝 q, u y = p1Mob (R q) (pt 2) := fun q hq => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hp.mono fun y hy => by rw [hRq, hp.self_of_nhds, hy]
    · exact (hF q hq).mono fun y hy => by rw [hRq, hy]
  obtain ⟨c, h1, h2, h3, h4⟩ := p1hd_lift_ghost_rot hu h0 (insert p F) R hloc
  have hq : p1Mob c₀ (pt 2) = p1Mob (R p) (pt 2) := by rw [hRq, hp.self_of_nhds]
  refine ⟨fun y => p1hdMul (c y) (p1hdInv (R p)), fun y =>
    p1hdMul_smoothAt (h1 y) contMDiffAt_const, fun y => (h4 (fun q _ => hR q) y).mul (hR p).inv,
    fun y => ?_, ?_, fun q hq => ?_⟩
  · rw [p1Mob_p1hdMul, hq, p1Mob_p1hdMul, p1Mob_p1hdInv, p1MobInv_p1Mob, h2]
  · filter_upwards [h3 p (Finset.mem_insert_self p F)] with y hy
    rw [hy]
    exact p1Mob_inj fun w => by rw [p1Mob_p1hdMul, p1Mob_p1hdInv, p1Mob_p1MobInv, p1Mob_std]
  · have h := h3 q (Finset.mem_insert_of_mem hq)
    filter_upwards [h] with y hy
    rw [hy, h.self_of_nhds]

/-! ## The rotations are a compact set of triples -/

/-- The triples of rotations are the positive orthonormal frames. -/
theorem p1hd_isRot_iff (c : p1Conf3) : P1hdIsRot c ↔
    inner ℝ (c.1.2.2 : E3) c.1.1 = 0 ∧ crossL (c.1.2.2 : E3) c.1.1 = c.1.2.1 := by
  have hn : ∀ y : S2, inner ℝ (y : E3) y = 1 := fun y => by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
  have e1 : inner ℝ ((pt 2 : S2) : E3) (pt 0 : S2) = 0 := by simp [pt, inner_E3]
  have e2 : crossL ((pt 2 : S2) : E3) (pt 0 : S2) = (pt 1 : S2) := by
    ext i; fin_cases i <;> simp [p1hd_c0, p1hd_c1, p1hd_c2, pt]
  constructor
  · rintro ⟨R, hR, h⟩
    have h0 : (c.1.1 : E3) = R (pt 0 : S2) :=
      congrArg Subtype.val ((p1Mob_eval c 0).symm.trans (h (pt 0)))
    have h1 : (c.1.2.1 : E3) = R (pt 1 : S2) :=
      congrArg Subtype.val ((p1Mob_eval c 1).symm.trans (h (pt 1)))
    have h2 : (c.1.2.2 : E3) = R (pt 2 : S2) :=
      congrArg Subtype.val ((p1Mob_eval c 2).symm.trans (h (pt 2)))
    rw [h0, h1, h2, R.inner_map_map, ← hR, e2]
    exact ⟨e1, rfl⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨R, hR, h⟩ := p1hd_frm_isRot (hn (pt 2)) (hn (pt 0)) e1 (hn c.1.2.2) (hn c.1.1) h1
    obtain ⟨-, -, c3, c4, c5⟩ := p1hd_cross_basis (hn (pt 2)) (hn (pt 0)) e1
    have c4' : inner ℝ (crossL ((pt 2 : S2) : E3) (pt 0 : S2)) (pt 0 : S2) = 0 := by
      rw [real_inner_comm]; exact c5
    have k0 : R (pt 0 : S2) = (c.1.1 : E3) := by
      rw [h, p1hdFrm_apply, hn, c4', e1]; simp
    have k1 : R (pt 1 : S2) = (c.1.2.1 : E3) := by
      rw [← e2, h, p1hdFrm_apply, c3, c5, c4, h2]; simp
    have k2 : R (pt 2 : S2) = (c.1.2.2 : E3) := by
      rw [h, p1hdFrm_V (hn _) (hn _) e1]
    have hc : c = p1hdConf R := Subtype.ext (Prod.ext (Subtype.ext k0.symm)
      (Prod.ext (Subtype.ext k1.symm) (Subtype.ext k2.symm)))
    rw [hc]
    exact ⟨R, hR, p1Mob_p1hdConf hR⟩

/-- **The rotations are a compact subset of the Möbius maps.** -/
theorem p1hd_isCompact_rot : IsCompact {c : p1Conf3 | P1hdIsRot c} := by
  set K : Set (S2 × S2 × S2) := {c | inner ℝ (c.2.2 : E3) c.1 = 0 ∧
    crossL (c.2.2 : E3) c.1 = c.2.1} with hK
  have hKc : IsCompact K := by
    have c0 : Continuous fun c : S2 × S2 × S2 => (c.1 : E3) :=
      continuous_subtype_val.comp continuous_fst
    have c1 : Continuous fun c : S2 × S2 × S2 => (c.2.1 : E3) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
    have c2 : Continuous fun c : S2 × S2 × S2 => (c.2.2 : E3) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
    exact ((isClosed_eq (c2.inner c0) continuous_const).inter
      (isClosed_eq ((crossL.continuous.comp c2).clm_apply c0) c1)).isCompact
  have hKs : K ⊆ range (Subtype.val : p1Conf3 → S2 × S2 × S2) := by
    rintro ⟨x, y, z⟩ ⟨h1, h2⟩
    have hn : ∀ y : S2, inner ℝ (y : E3) y = 1 := fun y => by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    change inner ℝ (z : E3) x = 0 at h1
    change crossL (z : E3) x = y at h2
    obtain ⟨-, -, -, c4, c5⟩ := p1hd_cross_basis (hn z) (hn x) h1
    rw [h2] at c4 c5
    refine ⟨⟨(x, y, z), fun h => ?_, fun h => ?_, fun h => ?_⟩, rfl⟩
    · rw [show x = y from h, hn] at c5; exact one_ne_zero c5
    · rw [show x = z from h, hn] at h1; exact one_ne_zero h1
    · rw [show y = z from h, hn] at c4; exact one_ne_zero c4
  have h := ((Topology.IsInducing.subtypeVal
    (t := (p1Conf3 : Set (S2 × S2 × S2)))).isCompact_preimage_iff hKs).2 hKc
  convert h using 1
  ext c
  exact p1hd_isRot_iff c

/-- The products of rotations with a fixed Möbius map form compact sets. -/
theorem p1hd_isCompact_mul (c₀ : p1Conf3) :
    IsCompact {c : p1Conf3 | ∃ ρ, P1hdIsRot ρ ∧ (c = p1hdMul c₀ ρ ∨ c = p1hdMul ρ c₀)} := by
  have h1 : Continuous fun ρ : p1Conf3 => p1hdMul c₀ ρ := continuous_iff_continuousAt.2 fun ρ =>
    (p1hdMul_smoothAt (IM := p1I3) contMDiffAt_const contMDiffAt_id).continuousAt
  have h2 : Continuous fun ρ : p1Conf3 => p1hdMul ρ c₀ := continuous_iff_continuousAt.2 fun ρ =>
    (p1hdMul_smoothAt (IM := p1I3) contMDiffAt_id contMDiffAt_const).continuousAt
  convert (p1hd_isCompact_rot.image h1).union (p1hd_isCompact_rot.image h2) using 1
  ext c
  constructor
  · rintro ⟨ρ, hρ, rfl | rfl⟩
    exacts [Or.inl ⟨ρ, hρ, rfl⟩, Or.inr ⟨ρ, hρ, rfl⟩]
  · rintro (⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩)
    exacts [⟨ρ, hρ, Or.inl rfl⟩, ⟨ρ, hρ, Or.inr rfl⟩]

/-! ## 1. Two spheres -/

/-- **The twist on two spheres.** -/
theorem p1hd_twist_two {u : S22 → S2}
    (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y : S2 => u (Sum.inl y))
    (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y : S2 => u (Sum.inr y))
    (hcl : sphere3.area omS2 (fun y : S2 => u (Sum.inl y)) (pt 0) = p1soA)
    (h0 : sphere3.area omS2 (fun y : S2 => u (Sum.inr y)) (pt 0) = 0) {c₀ : p1Conf3}
    (h₁ : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inl y) = p1Mob c₀ y)
    (h₂ : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inr y) = p1Mob c₀ (pt 2)) :
    ∃ A : P1hdTw twoSpheres, (∀ y : S22, A.act p1NFold y = u y) ∧
      A.c (Sum.inl (pt 2) : S22) = c₀ ∧
      (∀ y : S2, ∃ ρ, P1hdIsRot ρ ∧ A.c (Sum.inl y : S22) = p1hdMul c₀ ρ) ∧
      ∀ y : S2, ∃ ρ, P1hdIsRot ρ ∧ A.c (Sum.inr y : S22) = p1hdMul ρ c₀ := by
  obtain ⟨c, hc, hcr, hcu, hcp⟩ := p1hd_lift_main_rot hu₁ ((p1hd_class_iff _).2 hcl) h₁
  obtain ⟨d, hd, hdr, hdu, hdp, -⟩ := p1hd_ghost_rot hu₂ h0 h₂ ∅
    fun q hq => absurd hq (Finset.notMem_empty q)
  have n₁ : ∀ᶠ y in 𝓝 (pt 2 : S2), p1hdMul c₀ (c y) = c₀ :=
    hcp.mono fun y hy => by rw [hy, p1hdMul_std]
  have n₂ : ∀ᶠ y in 𝓝 (pt 2 : S2), p1hdMul (d y) c₀ = c₀ :=
    hdp.mono fun y hy => by rw [hy, p1hd_std_mul]
  let C : S22 → p1Conf3 := Sum.elim (fun y => p1hdMul c₀ (c y)) fun y => p1hdMul (d y) c₀
  have hC : ContMDiff 𝓘(ℝ, E2) p1I3 ∞ C :=
    ContMDiff.sumElim (fun y => p1hdMul_smoothAt contMDiffAt_const (hc y))
      fun y => p1hdMul_smoothAt (hd y) contMDiffAt_const
  have m₁ : ∀ᶠ y in 𝓝 (Sum.inl (pt 2) : S2 ⊕ S2), C y = c₀ := by
    rw [nhds_inl, eventually_map]; exact n₁
  have m₂ : ∀ᶠ y in 𝓝 (Sum.inr (pt 2) : S2 ⊕ S2), C y = c₀ := by
    rw [nhds_inr, eventually_map]; exact n₂
  refine ⟨⟨C, hC, fun p hp => ⟨c₀, fun z hz => ?_⟩⟩, fun y => ?_, n₁.self_of_nhds,
    fun y => ⟨c y, hcr y, rfl⟩, fun y => ⟨d y, hdr y, rfl⟩⟩
  · obtain rfl : p = s(Sum.inl (pt 2), Sum.inr (pt 2)) := hp
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact m₁
    · exact m₂
  · rcases y with y | y
    · exact hcu y
    · exact hdu y

/-! ## 2. Trees of spheres -/

/-- **A twist of a tree of spheres** from families on its components with common constant values
near the two ends of each node. -/
def p1hdTree {m : ℕ} (T : SphTree m) (C : Fin (T.k + 1) → S2 → p1Conf3)
    (hC : ∀ v, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (C v))
    (hn : ∀ j : Fin T.k, ∃ c₀, (∀ᶠ y in 𝓝 (ntSignPt (T.sgn j)), C (T.par j) y = c₀) ∧
      ∀ᶠ y in 𝓝 (pt 2 : S2), C j.succ y = c₀) : P1hdTw T.X where
  c y := C (NTSph.proj T.k y).1 (NTSph.proj T.k y).2
  smooth y := by
    obtain ⟨v, z, rfl⟩ := NTSph.exists_comp y
    refine (NTSph.contMDiffAt_comp_iff T.k v _ z).2 ((hC v z).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun w => by simp only [comp_apply, NTSph.proj_comp]
  const p hp := by
    obtain ⟨j, rfl⟩ := hp
    obtain ⟨c₀, h1, h2⟩ := hn j
    have key : ∀ v (z : S2), (∀ᶠ y in 𝓝 z, C v y = c₀) → ∀ᶠ y in 𝓝 (NTSph.comp T.k v z),
        C (NTSph.proj T.k y).1 (NTSph.proj T.k y).2 = c₀ := fun v z h => by
      rw [← (NTSph.isOpenEmbedding_comp T.k v).map_nhds_eq, eventually_map]
      exact h.mono fun y hy => by simp only [NTSph.proj_comp]; exact hy
    refine ⟨c₀, fun z hz => ?_⟩
    rcases Sym2.mem_iff.1 hz with rfl | rfl
    · exact key _ _ h1
    · exact key _ _ h2

lemma p1hdTree_comp {m : ℕ} (T : SphTree m) (C : Fin (T.k + 1) → S2 → p1Conf3) (hC) (hn)
    (v : Fin (T.k + 1)) (z : S2) : (p1hdTree T C hC hn).c (NTSph.comp T.k v z) = C v z := by
  change C (NTSph.proj T.k _).1 (NTSph.proj T.k _).2 = _
  rw [NTSph.proj_comp]

/-- **The twist on the tree of two spheres**, `u₀ = p1NFold`. -/
theorem p1hd_twist_tree2 {u : S22 → S2}
    (hu₁ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y : S2 => u (Sum.inl y))
    (hu₂ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun y : S2 => u (Sum.inr y))
    (hcl : sphere3.area omS2 (fun y : S2 => u (Sum.inl y)) (pt 0) = p1soA)
    (h0 : sphere3.area omS2 (fun y : S2 => u (Sum.inr y)) (pt 0) = 0) {c₀ : p1Conf3}
    (h₁ : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inl y) = p1Mob c₀ y)
    (h₂ : ∀ᶠ y in 𝓝 (pt 2 : S2), u (Sum.inr y) = p1Mob c₀ (pt 2)) :
    ∃ A : P1hdTw sphTree2.X, (∀ y : S22, A.act p1NFold y = u y) ∧
      A.c (Sum.inl (pt 2) : S22) = c₀ ∧
      (∀ y : S2, ∃ ρ, P1hdIsRot ρ ∧ A.c (Sum.inl y : S22) = p1hdMul c₀ ρ) ∧
      ∀ y : S2, ∃ ρ, P1hdIsRot ρ ∧ A.c (Sum.inr y : S22) = p1hdMul ρ c₀ := by
  obtain ⟨A, h⟩ := p1hd_twist_two hu₁ hu₂ hcl h0 h₁ h₂
  refine ⟨⟨A.c, A.smooth, fun p hp => A.const p ?_⟩, h⟩
  obtain ⟨j, rfl⟩ := hp
  change Fin 1 at j
  fin_cases j
  rfl

/-- A twist does not see the marked points. -/
def P1hdTw.forget {m m' : ℕ} {X : NodalSurface m} (A : P1hdTw X) (f : Fin m' ↪ Fin m) :
    P1hdTw (X.forgetMarked f) := ⟨A.c, A.smooth, A.const⟩

/-! ## 3. The chain of three spheres -/

/-- **The twist on the chain of three spheres.**  Let `u v`, `v = 0, 1, 2`, be smooth maps of the
components, of degree one for `v = 0` and zero for `v = 1, 2`, with `u 0 = M_{c₀}` near `e₂`, `u 1`
constant near `e₂` and `-e₂`, `u 2` constant near `e₂`, and with equal values at the two points of
each node.  Then `u = A · u₀` for a twist `A`, `u₀` the identity on the first and `e₂` on the other
components. -/
theorem p1hd_twist_chain {u : Fin 3 → S2 → S2} (hu : ∀ v, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (u v))
    (hcl : sphere3.area omS2 (u 0) (pt 0) = p1soA) (h1 : sphere3.area omS2 (u 1) (pt 0) = 0)
    (h2 : sphere3.area omS2 (u 2) (pt 0) = 0) {c₀ : p1Conf3}
    (n0 : ∀ᶠ y in 𝓝 (pt 2 : S2), u 0 y = p1Mob c₀ y)
    (n1 : ∀ᶠ y in 𝓝 (pt 2 : S2), u 1 y = p1Mob c₀ (pt 2))
    (n1' : ∀ᶠ y in 𝓝 (-pt 2 : S2), u 1 y = u 1 (-pt 2))
    (n2 : ∀ᶠ y in 𝓝 (pt 2 : S2), u 2 y = u 1 (-pt 2)) :
    ∃ A : P1hdTw chain3.X, (∀ v y, A.act ntCentre3.fold (NTSph.comp 2 v y) = u v y) ∧
      A.c (NTSph.comp 2 0 (pt 2)) = c₀ ∧
      (∀ y : S2, ∃ ρ, P1hdIsRot ρ ∧ A.c (NTSph.comp 2 0 y) = p1hdMul c₀ ρ) ∧
      ∀ v : Fin 3, v ≠ 0 → ∀ y : S2, ∃ ρ, P1hdIsRot ρ ∧
        A.c (NTSph.comp 2 v y) = p1hdMul ρ c₀ := by
  obtain ⟨c, hc, hcr, hcu, hcp⟩ := p1hd_lift_main_rot (hu 0) ((p1hd_class_iff _).2 hcl) n0
  obtain ⟨d, hd, hdr, hdu, hdp, hdF⟩ := p1hd_ghost_rot (hu 1) h1 n1 {-pt 2}
    fun q hq => by rw [Finset.mem_singleton.1 hq]; exact n1'
  have hdq := hdF (-pt 2) (Finset.mem_singleton_self _)
  obtain ⟨e, he, her, heu, hep, -⟩ := p1hd_ghost_rot (hu 2) h2 (c₀ := p1hdMul (d (-pt 2)) c₀)
    (n2.mono fun y hy => by rw [hy, hdu]) ∅ fun q hq => absurd hq (Finset.notMem_empty q)
  let C : Fin 3 → S2 → p1Conf3 := ![fun y => p1hdMul c₀ (c y), fun y => p1hdMul (d y) c₀,
    fun y => p1hdMul (e y) (p1hdMul (d (-pt 2)) c₀)]
  have hC : ∀ v, ContMDiff 𝓘(ℝ, E2) p1I3 ∞ (C v) := fun v => by
    fin_cases v
    · exact fun y => p1hdMul_smoothAt contMDiffAt_const (hc y)
    · exact fun y => p1hdMul_smoothAt (hd y) contMDiffAt_const
    · exact fun y => p1hdMul_smoothAt (he y) contMDiffAt_const
  have hn : ∀ j : Fin chain3.k, ∃ c₀, (∀ᶠ y in 𝓝 (ntSignPt (chain3.sgn j)),
      C (chain3.par j) y = c₀) ∧ ∀ᶠ y in 𝓝 (pt 2 : S2), C j.succ y = c₀ := fun j => by
    change Fin 2 at j
    fin_cases j
    · refine ⟨c₀, ?_, ?_⟩
      · exact hcp.mono fun y hy => by
          change p1hdMul c₀ (c y) = c₀
          rw [hy, p1hdMul_std]
      · exact hdp.mono fun y hy => by
          change p1hdMul (d y) c₀ = c₀
          rw [hy, p1hd_std_mul]
    · refine ⟨p1hdMul (d (-pt 2)) c₀, ?_, ?_⟩
      · exact hdq.mono fun y hy => by
          change p1hdMul (d y) c₀ = _
          rw [hy]
      · exact hep.mono fun y hy => by
          change p1hdMul (e y) (p1hdMul (d (-pt 2)) c₀) = _
          rw [hy, p1hd_std_mul]
  have hA := p1hdTree_comp chain3 C hC hn
  refine ⟨p1hdTree chain3 C hC hn, fun v y => ?_, ?_, fun y => ⟨c y, hcr y, hA 0 y⟩,
    fun v hv y => ?_⟩
  · have h3 : (p1hdTree chain3 C hC hn).act ntCentre3.fold (NTSph.comp 2 v y) =
        p1Mob (C v y) (ntCentre3.u v y) :=
      congrArg₂ (fun (a : p1Conf3) (b : S2) => p1Mob a b) (hA v y) (ntCentre3.fold_comp_apply v y)
    rw [h3]
    fin_cases v
    · have h4 : ntCentre3.u 0 = id := NTCentre.std_u_main (Finset.mem_singleton_self 0)
      change p1Mob (p1hdMul c₀ (c y)) (ntCentre3.u 0 y) = _
      rw [h4]; exact hcu y
    · have h4 : ntCentre3.u 1 = fun _ => pt 2 := ntCentre3.u_ghost (v := 1) (by decide)
      change p1Mob (p1hdMul (d y) c₀) (ntCentre3.u 1 y) = _
      rw [h4]; exact hdu y
    · have h4 : ntCentre3.u 2 = fun _ => pt 2 := ntCentre3.u_ghost (v := 2) (by decide)
      change p1Mob (p1hdMul (e y) (p1hdMul (d (-pt 2)) c₀)) (ntCentre3.u 2 y) = _
      rw [h4]; exact heu y
  · refine (hA 0 (pt 2)).trans ?_
    change p1hdMul c₀ (c (pt 2)) = c₀
    rw [hcp.self_of_nhds, p1hdMul_std]
  · fin_cases v
    · exact absurd rfl hv
    · exact ⟨d y, hdr y, hA 1 y⟩
    · refine ⟨p1hdMul (e y) (d (-pt 2)), (her y).mul (hdr _), (hA 2 y).trans ?_⟩
      change p1hdMul (e y) (p1hdMul (d (-pt 2)) c₀) = _
      exact p1Mob_inj fun w => by simp only [p1Mob_p1hdMul]

/-! ## 4. The hypotheses hold for the centres -/

/-- The Möbius maps have the area of `S²` and the constant maps have area `0`. -/
theorem p1hd_area_centre (c₀ : p1Conf3) (q : S2) :
    sphere3.area omS2 (p1Mob c₀) (pt 0) = p1soA ∧
      sphere3.area omS2 (fun _ : S2 => q) (pt 0) = 0 := by
  refine ⟨p1hd_area_mob contMDiff_id c₀ (pt 0), p1hd_area_off contMDiff_const (q := q)
    (fun _ h => ?_) _⟩
  have h1 := congrArg (fun v : S2 => inner ℝ (q : E3) (v : E3)) h
  simp only [coe_neg_sphere, inner_neg_right, real_inner_self_eq_norm_sq,
    norm_eq_of_mem_sphere] at h1
  norm_num at h1

end GWMemoir
