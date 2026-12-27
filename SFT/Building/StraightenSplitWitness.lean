import SFT.Building.StraightenSplitCyl
import SFT.Building.SphereSurface
import SFT.Building.MapSpace

/-!
# Decomposition of the members of a uniformizing family: an example for the hypotheses

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6.

`chain m` is the noded sphere with the components `0, …, m`, where the point `0` of the component `i` and the point `∞` of the component `i + 1` form a nodal pair. It is cut at all nodal pairs
(`isCut_chain`). With the coordinates `2ζ` at `0` and `2/ζ` at `∞` the components `1, …, m - 1` are trivial cylinders with `φ = 1/ζ`, `φ' = ζ`, `d₁ = d₂ = s = 2`: **`isCyls_chain`**. So the hypotheses of
`VaryGluing.exists_split_drop` on the pieces hold for lists of cylinders of any length, also for cylinders which are joined with each other.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Metric Function
open scoped ContDiff Manifold
open GWMemoir GWMemoir.General SmallDiskStructure

noncomputable section

namespace SFT

open NodedSurface

/-- The nodal pair of the components `i` and `i + 1`. -/
def chainPair {m : ℕ} (i : Fin m) : Sym2 (spheres (Fin (m + 1))).S := s(sp i.castSucc zeroS, sp i.succ inftyS)

theorem mem_chainPair {m : ℕ} {i : Fin m} {x : (spheres (Fin (m + 1))).S} : x ∈ chainPair i ↔ x = sp i.castSucc zeroS ∨ x = sp i.succ inftyS := Sym2.mem_iff

/-- **A chain of `m + 1` spheres.** -/
def chain (m : ℕ) : NodalSurface 0 where
  S := (spheres (Fin (m + 1))).S
  j := (spheres (Fin (m + 1))).j
  marked := ⟨Fin.elim0, fun i => i.elim0⟩
  nodes := range chainPair
  finite_nodes := finite_range _
  not_diag := by
    rintro _ ⟨i, rfl⟩ h
    exact zeroS_ne_inftyS (sp_inj.1 (Sym2.mk_isDiag_iff.1 h)).2
  disjoint := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ x hx hx'
    rcases mem_chainPair.1 hx with rfl | rfl <;> rcases mem_chainPair.1 hx' with h | h
    · rw [Fin.castSucc_injective _ (sp_inj.1 h).1]
    · exact absurd (sp_inj.1 h).2 zeroS_ne_inftyS
    · exact absurd (sp_inj.1 h).2.symm zeroS_ne_inftyS
    · rw [Fin.succ_injective _ (sp_inj.1 h).1]
  marked_not_nodal i := i.elim0
  connected := by
    let r := fun x y : (spheres (Fin (m + 1))).S => s(x, y) ∈ range (chainPair (m := m))
    have h1 : ∀ i : Fin (m + 1), IsPreconnected (Quot.mk r '' range (sp i)) := fun i =>
      ((isPreconnected_range (isOpenEmbedding_sp i).continuous)).image _ continuous_quot_mk.continuousOn
    have h2 : ∀ (i : Fin (m + 1)) (p : S2), ∃ t : Set (Quot r), IsPreconnected t ∧ Quot.mk r (sp 0 zeroS) ∈ t ∧ Quot.mk r (sp i p) ∈ t := fun i => by
      induction i using Fin.induction with
      | zero => exact fun p => ⟨_, h1 0, ⟨_, ⟨zeroS, rfl⟩, rfl⟩, ⟨_, ⟨p, rfl⟩, rfl⟩⟩
      | succ i ih =>
        intro p
        obtain ⟨t, a1, a2, a3⟩ := ih zeroS
        have a4 : Quot.mk r (sp i.castSucc zeroS) = Quot.mk r (sp i.succ inftyS) := Quot.sound ⟨i, rfl⟩
        exact ⟨t ∪ Quot.mk r '' range (sp i.succ), a1.union _ a3 (a4 ▸ ⟨_, ⟨inftyS, rfl⟩, rfl⟩) (h1 _), Or.inl a2, Or.inr ⟨_, ⟨p, rfl⟩, rfl⟩⟩
    have h3 : IsPreconnected (univ : Set (Quot r)) := isPreconnected_of_forall (Quot.mk r (sp 0 zeroS)) fun q _ => by
      obtain ⟨⟨i, p⟩, rfl⟩ := Quot.exists_rep q
      obtain ⟨t, a1, a2, a3⟩ := h2 i p
      exact ⟨t, subset_univ _, a2, a3, a1⟩
    exact { isPreconnected_univ := h3, toNonempty := ⟨Quot.mk r (sp 0 zeroS)⟩ }

variable {m : ℕ}

/-- The pieces: `m + 1` spheres. -/
abbrev chainZ (m : ℕ) : Fin (m + 1) → NodalSurface 0 := fun _ => sph

/-- The identity. -/
def chainκ (m : ℕ) : (NodedSurface.sigma (chainZ m)).S → (chain m).S := fun x => x

theorem isCut_chain (m : ℕ) : IsCut (chain m) (chainZ m) (chainκ m) where
  emb :=
    { emb := IsOpenEmbedding.id
      smooth := contMDiff_id
      inv := fun y => ⟨fun x => x, fun _ => rfl, contMDiffAt_id⟩
      holo := fun y v => by
        have h : ∀ v : E2, (show E2 →L[ℝ] E2 from mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (chainκ m) y) v = v := fun v =>
          congrArg (fun L : E2 →L[ℝ] E2 => L v) (mfderiv_id (I := 𝓘(ℝ, E2)) (x := y))
        exact (h _).trans (congrArg _ (h v).symm) }
  surj x := ⟨x, rfl⟩
  nodes x y h := by
    obtain ⟨c, q, hq, -⟩ := h
    exact absurd hq (notMem_empty q)

theorem inner_chain (x : nodalPts (chain m)) : x ∉ IsCut.inner (chainκ m) (isCut_chain m) := fun h => by
  obtain ⟨b, y, rfl⟩ := (isCut_chain m).mem_inner.1 h
  obtain ⟨e, he, -⟩ := y.2
  exact absurd he (notMem_empty e)

theorem nodal_chain (x : nodalPts (chain m)) : x.1.2 = zeroS ∨ x.1.2 = inftyS := by
  obtain ⟨_, ⟨i, rfl⟩, hx⟩ := x.2
  rcases mem_chainPair.1 hx with h | h
  · exact Or.inl (by rw [h]; rfl)
  · exact Or.inr (by rw [h]; rfl)

theorem half_ne : ((2⁻¹ : ℝ) : ℂ) ≠ 0 := by norm_num

theorem holChart_sph {φ : OpenPartialHomeomorph S2 ℂ} (h : HolChart jStd φ) {p : S2} (hp : p ∈ φ.source) (h0 : φ p = 0) : sph.IsHolChart φ p :=
  P1soHolChart.isHolChart (X := sph) (φ := φ) ⟨h.smooth, h.smooth_symm, h.holo⟩ hp h0

open Classical in
/-- The coordinate `2ζ` at `0`, and `2/ζ` at the other points. -/
def chainCoord (p : S2) : OpenPartialHomeomorph S2 ℂ := scaleChart (if p = zeroS then zetaS else etaS) 2⁻¹ half_ne

theorem chainCoord_zero : chainCoord zeroS = scaleChart zetaS 2⁻¹ half_ne := by rw [chainCoord, if_pos rfl]

theorem chainCoord_infty : chainCoord inftyS = scaleChart etaS 2⁻¹ half_ne := by rw [chainCoord, if_neg zeroS_ne_inftyS.symm]

theorem chainCoord_spec {p : S2} (hp : p = zeroS ∨ p = inftyS) : sph.IsHolChart (chainCoord p) p ∧ ∀ w, w ∈ (chainCoord p).target := by
  have key : ∀ φ : OpenPartialHomeomorph S2 ℂ, HolChart jStd φ → φ.target = univ → p ∈ φ.source → φ p = 0 → sph.IsHolChart (scaleChart φ 2⁻¹ half_ne) p ∧ ∀ w, w ∈ (scaleChart φ 2⁻¹ half_ne).target :=
    fun φ h1 h2 h3 h4 => by
      have h5 : sph.IsHolChart φ p := holChart_sph h1 h3 h4
      have h6 := scaleChart_hol half_ne (p1jc_holChart h5)
      refine ⟨⟨(scaleChart_source (φ := φ) half_ne).symm ▸ h3, ?_, fun y hy => ⟨(h6.smooth y hy).mdifferentiableAt (by simp), h6.holo y hy⟩⟩, fun w => ?_⟩
      · change (((2⁻¹ : ℝ) : ℂ))⁻¹ * φ p = 0
        rw [h4, mul_zero]
      · exact (mem_scaleChart_target (φ := φ) half_ne).2 (h2.symm ▸ mem_univ _)
  rcases hp with rfl | rfl
  · rw [chainCoord_zero]; exact key _ holChart_zetaS zetaS_target zeroS_mem_zetaS zetaS_zeroS
  · rw [chainCoord_infty]; exact key _ holChart_etaS etaS_target inftyS_mem_etaS etaS_inftyS

theorem chainCoord_symm (p : S2) (w : ℂ) : (chainCoord p).symm w = if p = zeroS then zetaS.symm (w / 2) else etaS.symm (w / 2) := by
  classical
  have h : (((2⁻¹ : ℝ) : ℂ)) * w = w / 2 := by push_cast; ring
  rw [chainCoord, scaleChart_symm, h]
  by_cases hp : p = zeroS
  · rw [if_pos hp, if_pos hp]
  · rw [if_neg hp, if_neg hp]

/-- The two discs on one sphere are disjoint. -/
theorem chainCoord_disjoint {w w' : ℂ} (hw : ‖w‖ ≤ 1) (hw' : ‖w'‖ ≤ 1) : (zetaS.symm (w / 2) : S2) ≠ etaS.symm (w' / 2) := fun h => by
  have h1 : (zetaS.symm (w / 2) : S2) ∈ zetaS.source := zetaS.map_target (by rw [zetaS_target]; trivial)
  have h2 : (zetaS.symm (w / 2) : S2) ∈ etaS.source := by rw [h]; exact etaS.map_target (by rw [etaS_target]; trivial)
  have h3 := stereo_mul h1 h2
  rw [zetaS_symm_apply, h, etaS_symm_apply] at h3
  have h4 := congrArg norm h3
  rw [norm_mul, norm_div, norm_div, norm_one] at h4
  norm_num at h4
  nlinarith [norm_nonneg w, norm_nonneg w']

/-- **The discs `|2ζ| ≤ 1`, `|2/ζ| ≤ 1`.** -/
def chainDiscs (m : ℕ) : SmallDiskStructure (chain m) where
  chart x := sigmaChart (Y := chainZ m) x.1.1 (chainCoord x.1.2)
  hol x := p1jc_holChart (X := chain m) (x := x.1) (sigmaChart_isHolChart (Y := chainZ m) x.1.1 _ (chainCoord_spec (nodal_chain x)).1)
  mem x := (sigmaChart_isHolChart (Y := chainZ m) x.1.1 _ (chainCoord_spec (nodal_chain x)).1).1
  zero x := (sigmaChart_isHolChart (Y := chainZ m) x.1.1 _ (chainCoord_spec (nodal_chain x)).1).2.1
  target x w _ := by
    have h := sigmaChart_target (Y := chainZ m) x.1.1 (chainCoord x.1.2)
    exact h.symm ▸ (chainCoord_spec (nodal_chain x)).2 w
  disjoint x y hxy := by
    rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩ ⟨w', hw', h⟩
    have h1 : (⟨y.1.1, (chainCoord y.1.2).symm w'⟩ : (spheres (Fin (m + 1))).S) = ⟨x.1.1, (chainCoord x.1.2).symm w⟩ :=
      (sigmaChart_symm (Y := chainZ m) _ _ _).symm.trans (h.trans (sigmaChart_symm (Y := chainZ m) _ _ _))
    obtain ⟨h2, h3⟩ := sp_inj.1 h1
    have hw := mem_closedBall_zero_iff.1 hw
    have hw' := mem_closedBall_zero_iff.1 hw'
    have h3 := (chainCoord_symm _ _).symm.trans (h3.trans (chainCoord_symm _ _))
    have h4 : x.1.2 ≠ y.1.2 := fun h => hxy (Subtype.ext (sp_inj.2 ⟨h2.symm, h⟩))
    rcases nodal_chain x with hx | hx <;> rcases nodal_chain y with hy | hy
    · exact h4 (hx.trans hy.symm)
    · rw [hx, hy, if_neg zeroS_ne_inftyS.symm, if_pos rfl] at h3; exact chainCoord_disjoint hw hw' h3.symm
    · rw [hx, hy, if_neg zeroS_ne_inftyS.symm, if_pos rfl] at h3; exact chainCoord_disjoint hw' hw h3
    · exact h4 (hx.trans hy.symm)
  marked x i := i.elim0

theorem mem_disk_chain (x : nodalPts (chain m)) (i : Fin (m + 1)) (hi : x.1.1 = i) (w : ℂ) :
    ((⟨i, (chainCoord x.1.2).symm w⟩ : (spheres (Fin (m + 1))).S) ∈ (chainDiscs m).disk x 1 ↔ ‖w‖ < 1) ∧ (chainDiscs m).chart x (⟨i, (chainCoord x.1.2).symm w⟩ : (spheres (Fin (m + 1))).S) = w := by
  subst hi
  have h1 := (chainCoord_spec (nodal_chain x)).2 w
  have h2 : (chainDiscs m).chart x (⟨x.1.1, (chainCoord x.1.2).symm w⟩ : (spheres (Fin (m + 1))).S) = w :=
    (sigmaChart_apply (Y := chainZ m) x.1.1 (chainCoord x.1.2) _).trans ((chainCoord x.1.2).right_inv h1)
  refine ⟨⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩, h2⟩
  · have := h.2; rwa [h2] at this
  · have h3 := sigmaChart_source (Y := chainZ m) x.1.1 (chainCoord x.1.2)
    change _ ∈ (sigmaChart (Y := chainZ m) x.1.1 (chainCoord x.1.2)).source
    rw [h3]; exact ⟨_, (chainCoord x.1.2).map_target h1, rfl⟩
  · rw [h2]; exact h

/-- The nodal points `∞` and `0` of the component `i`, `0 < i < m`. -/
theorem infty_nodal (i : Fin m) : (sp i.succ inftyS : (spheres (Fin (m + 1))).S) ∈ nodalPts (chain m) := ⟨_, ⟨i, rfl⟩, mem_chainPair.2 (Or.inr rfl)⟩

theorem zero_nodal (i : Fin m) : (sp i.castSucc zeroS : (spheres (Fin (m + 1))).S) ∈ nodalPts (chain m) := ⟨_, ⟨i, rfl⟩, mem_chainPair.2 (Or.inl rfl)⟩

open Classical in
/-- The data of the cylinders; the values for `i = 0`, `i = m` are not used. -/
def chainCyl (m : ℕ) : CylPieces (chain (m + 1)) (chainZ (m + 1)) where
  e₁ b := if h : (sp b inftyS : (spheres (Fin (m + 2))).S) ∈ nodalPts (chain (m + 1)) then ⟨_, h⟩ else ⟨_, infty_nodal 0⟩
  e₂ b := if h : (sp b zeroS : (spheres (Fin (m + 2))).S) ∈ nodalPts (chain (m + 1)) then ⟨_, h⟩ else ⟨_, infty_nodal 0⟩
  φ _ := etaS
  φ' _ := zetaS
  d₁ _ := 2
  d₂ _ := 2
  s _ := 2

theorem partner_chain (x : nodalPts (chain m)) : (x.1.2 = zeroS ∧ (partner x).1.2 = inftyS ∧ ((x.1.1 : ℕ) : ℤ) < ((partner x).1.1 : ℕ)) ∨ (x.1.2 = inftyS ∧ (partner x).1.2 = zeroS) := by
  have h : s(x.1, (partner x).1) ∈ (chain m).nodes := pair_mem x
  obtain ⟨i, hi⟩ := h
  rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    rw [← h1, ← h2]
    exact ⟨rfl, rfl, by simp [sp]⟩
  · right
    rw [← h1, ← h2]
    exact ⟨rfl, rfl⟩

/-- **The components `1, …, m` of a chain of `m + 2` spheres are trivial cylinders** in the sense of `CylPieces.IsCyls`. -/
theorem isCyls_chain (m : ℕ) : (chainCyl m).IsCyls (isCut_chain (m + 1)) (chainDiscs (m + 1)) (fun x => (chainDiscs (m + 1)).chart x) (fun _ => jStd) (fun x => x.1.2 = zeroS) (fun x => ((x.1.1 : ℕ) : ℤ))
    ((List.finRange m).map fun i => i.castSucc.succ) := by
  have hmem : ∀ b ∈ (List.finRange m).map fun i : Fin m => i.castSucc.succ, ∃ i : Fin m, b = i.castSucc.succ := fun b hb => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
    exact ⟨i, rfl⟩
  have he₁ : ∀ i : Fin m, ((chainCyl m).e₁ i.castSucc.succ).1 = (sp i.castSucc.succ inftyS : (spheres (Fin (m + 2))).S) := fun i => by
    have h : (sp i.castSucc.succ inftyS : (spheres (Fin (m + 2))).S) ∈ nodalPts (chain (m + 1)) := infty_nodal i.castSucc
    exact congrArg Subtype.val (dif_pos h)
  have he₂ : ∀ i : Fin m, ((chainCyl m).e₂ i.castSucc.succ).1 = (sp i.castSucc.succ zeroS : (spheres (Fin (m + 2))).S) := fun i => by
    have h : (sp i.castSucc.succ zeroS : (spheres (Fin (m + 2))).S) ∈ nodalPts (chain (m + 1)) := by
      have := zero_nodal (m := m + 1) i.succ
      rwa [← Fin.succ_castSucc] at this
    exact congrArg Subtype.val (dif_pos h)
  have s1 : ∀ t : ℂ, (etaS.symm t : S2) = (chainCoord inftyS).symm (2 * t) := fun t => by rw [chainCoord_symm, if_neg zeroS_ne_inftyS.symm]; congr 1; ring
  have s2 : ∀ t : ℂ, (zetaS.symm t : S2) = (chainCoord zeroS).symm (2 * t) := fun t => by rw [chainCoord_symm, if_pos rfl]; congr 1; ring
  have k1 : ∀ (i : Fin m) (t : ℂ), ((⟨i.castSucc.succ, etaS.symm t⟩ : (spheres (Fin (m + 2))).S) ∈ (chainDiscs (m + 1)).disk ((chainCyl m).e₁ i.castSucc.succ) 1 ↔ ‖2 * t‖ < 1) ∧
      (chainDiscs (m + 1)).chart ((chainCyl m).e₁ i.castSucc.succ) (⟨i.castSucc.succ, etaS.symm t⟩ : (spheres (Fin (m + 2))).S) = 2 * t := fun i t => by
    have h := mem_disk_chain ((chainCyl m).e₁ i.castSucc.succ) i.castSucc.succ (by rw [he₁]; rfl) (2 * t)
    have h2 : ((chainCyl m).e₁ i.castSucc.succ).1.2 = inftyS := by rw [he₁]; rfl
    rwa [h2, ← s1] at h
  have k2 : ∀ (i : Fin m) (t : ℂ), ((⟨i.castSucc.succ, zetaS.symm t⟩ : (spheres (Fin (m + 2))).S) ∈ (chainDiscs (m + 1)).disk ((chainCyl m).e₂ i.castSucc.succ) 1 ↔ ‖2 * t‖ < 1) ∧
      (chainDiscs (m + 1)).chart ((chainCyl m).e₂ i.castSucc.succ) (⟨i.castSucc.succ, zetaS.symm t⟩ : (spheres (Fin (m + 2))).S) = 2 * t := fun i t => by
    have h := mem_disk_chain ((chainCyl m).e₂ i.castSucc.succ) i.castSucc.succ (by rw [he₂]; rfl) (2 * t)
    have h2 : ((chainCyl m).e₂ i.castSucc.succ).1.2 = zeroS := by rw [he₂]; rfl
    rwa [h2, ← s2] at h
  refine
    { nodup := ?_
      up_partner := fun x _ => ?_
      lt := fun x _ hx => ?_
      nodes := fun _ _ => rfl
      coord := fun b _ => ?_
      smooth₁ := fun b _ => ?_
      smooth₂ := fun b _ => ?_
      pt₁ := fun b hb => ?_
      pt₂ := fun b hb => ?_
      only := fun b hb x p hx => ?_
      not_up₁ := fun b hb => ?_
      up₂ := fun b hb => ?_
      le := fun b hb => ?_
      d₁_ne := fun _ _ => two_ne_zero
      d₂_ne := fun _ _ => two_ne_zero
      s_sq := fun _ _ => by change (2 : ℂ) ^ 2 = 2 * 2; norm_num
      disc₁ := fun b hb t => ?_
      disc₂ := fun b hb t => ?_
      val₁ := fun b hb t _ => ?_
      val₂ := fun b hb t _ => ?_ }
  · exact (List.nodup_finRange m).map fun i j h => Fin.castSucc_injective _ (Fin.succ_injective _ h)
  · rcases partner_chain x with ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · exact ⟨fun h => absurd (h2.symm.trans h) zeroS_ne_inftyS.symm, fun h => absurd h1 h⟩
    · exact ⟨fun _ h => zeroS_ne_inftyS.symm (h1.symm.trans h), fun _ => h2⟩
  · rcases partner_chain x with ⟨-, -, h3⟩ | ⟨h1, -⟩
    · exact h3
    · exact absurd (hx.symm.trans h1) zeroS_ne_inftyS
  · have h1 : etaS.symm 0 = inftyS := etaS_symm_zero
    have h2 : zetaS.symm 0 = zeroS := rfl
    have hc : (connectedComponent (inftyS : S2)) = univ := PreconnectedSpace.connectedComponent_eq_univ _
    change (ofNodal sph).IsCylCoord (etaS.symm 0) (zetaS.symm 0) etaS zetaS
    rw [h1, h2]
    exact ⟨holChart_sph holChart_etaS inftyS_mem_etaS etaS_inftyS, holChart_sph holChart_zetaS zeroS_mem_zetaS zetaS_zeroS, etaS_target, zetaS_target, by
        ext p
        refine mem_etaS_source.trans ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
        exact hc.symm ▸ mem_univ p, fun w hw => (congrArg zetaS.symm (inv_inv w).symm).trans (etaS_symm_of_ne (inv_ne_zero hw)).symm⟩
  · exact fun t => holChart_etaS.smooth_symm t (by rw [etaS_target]; trivial)
  · exact fun t => holChart_zetaS.smooth_symm t (by rw [zetaS_target]; trivial)
  · obtain ⟨i, rfl⟩ := hmem b hb
    rw [he₁]; exact congrArg (sp i.castSucc.succ) etaS_symm_zero
  · obtain ⟨i, rfl⟩ := hmem b hb
    rw [he₂]; rfl
  · obtain ⟨i, rfl⟩ := hmem b hb
    have hx' : x.1 = sp i.castSucc.succ p := hx.symm
    have h2 := nodal_chain x
    rw [hx'] at h2
    rcases h2 with h | h
    · exact Or.inr (Subtype.ext (by rw [he₂, hx']; exact congrArg (sp i.castSucc.succ) h))
    · exact Or.inl (Subtype.ext (by rw [he₁, hx']; exact congrArg (sp i.castSucc.succ) h))
  · obtain ⟨i, rfl⟩ := hmem b hb
    simp only [he₁]; exact zeroS_ne_inftyS.symm
  · obtain ⟨i, rfl⟩ := hmem b hb
    simp only [he₂]; rfl
  · obtain ⟨i, rfl⟩ := hmem b hb
    simp only [he₁, he₂]; exact le_rfl
  · obtain ⟨i, rfl⟩ := hmem b hb; exact (k1 i t).1
  · obtain ⟨i, rfl⟩ := hmem b hb; exact (k2 i t).1
  · obtain ⟨i, rfl⟩ := hmem b hb; exact (k1 i t).2
  · obtain ⟨i, rfl⟩ := hmem b hb; exact (k2 i t).2

end SFT
