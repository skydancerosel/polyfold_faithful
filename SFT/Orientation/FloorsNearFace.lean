import SFT.Orientation.VariationsFaceFloors
import SFT.Orientation.NeckSlices
import SFT.Orientation.TransportExists

/-!
# The operator at a building with two floors, in the chart at the face

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3–18.4; Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I* (Memoirs AMS 248, no. 1179), §4.

Let `c` be the centre of a chart at a building with two floors, `f` the filled section and `L₀ = D(f - s)(0)` the linearization in the chart at the face, where `s` is the sc⁺-section with `s = f` at `c`. We prove that `L₀` is, up to a compact operator, the direct sum of `0` on the gluing parameter and of the operators of the two floors, in the coordinates `(-ṙ, (ξ₂, ξ₁)) ∘ (1 + N)`. The proofs are ours.

* `Orientation.isCompactOperator_scDeriv_family`: a change of the fibres which is `1` at the centre changes the linearization by a compact operator.
* `IsFilledSection.exists_isReadSection_dShift`, `IsFilledSection.exists_near_isReadSection`: hence `L₀` is the linearization of a section which satisfies `IsReadSection`, up to a compact operator.
* `ChartData.partCut_op_eq`: the operator of a floor in the variables of the gluing has the values of the operator `partSplit`.
* `ChartData.near_floorS_parts`: the statement for the operators `partSplit`.
* **`ChartData.near_floorS`**: the statement for the operators in the variables of the gluing, with common constants at the interface.
* `ChartData.even_partVars`, `ChartData.even_partCond`: the variations of a floor with the constants at its free ends, and the values of its constraints, have even dimension.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.GroupoidalCategory
open SFT.Fredholm (Ambient tanMap)

noncomputable section

namespace SFT

/-! ## 1. A family of maps of the fibres -/

section Family

variable {E F : ScBanach}

/-- `D(g - s)(z) = Dg(z) - Ds(z)`. -/
theorem Orientation.scDeriv_sub_eq {U : Set (E 0)} (hU : IsScDomain E U) {g s : E 0 → F 0} (hg : IsScSmooth U g) (hs : IsScSmooth U s) {z : E 1} (hz : E.toBase 1 z ∈ U) : scDeriv U (fun v => g v - s v) z = scDeriv U g z - scDeriv U s z := by
  have d1 := (hg.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hz
  have d2 := (hs.isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hz
  have d3 := ((hg.sub hU hs).isSc1.isSc1With_scDeriv).hasFDerivWithinAt z hz
  have h1 := (hU.uniqueDiffWithinAt 1 z hz).eq d3 (d1.sub d2)
  exact ContinuousLinearMap.ext fun v => congrFun ((E.denseRange_inclK 0 1).equalizer (scDeriv U (fun v => g v - s v) z).continuous (scDeriv U g z - scDeriv U s z).continuous (funext fun x => DFunLike.congr_fun h1 x)) v

/-- The derivative of an sc⁺-section at `0` is compact. -/
theorem Orientation.isCompactOperator_scDeriv_zero {U : Set (E 0)} (hU : IsScDomain E U) (h0 : (0 : E 0) ∈ U) {s : E 0 → F 0} (hs : IsScPlus U s) : IsCompactOperator (scDeriv U s 0) :=
  (hs.isCompactOperator_deriv hU (x := 0) (by rw [ScBanach.mem_lvlSet, map_zero]; exact h0) (by
    have h1 : E.toBase 1 0 ∈ E.smooth := by rw [map_zero]; exact Submodule.zero_mem _
    obtain ⟨z', h2, h3⟩ := exists_smoothLvl_one_of_mem_smooth h1
    rwa [← E.toBase_injective 1 h2])).1

/-- **The derivative after a change of the fibres.** Let `f = T k` for a family `T` of isomorphisms of the fibres with `T_0 = 1`, and let the value `k 0` be smooth. Then `Df(0) - D(k - k 0)(0)` is compact. -/
theorem Orientation.isCompactOperator_scDeriv_family {C U : Set (E 0)} (hU : IsRelOpenInQuadrant E C U) (h0 : (0 : E 0) ∈ U) {T : E 0 → ScOperator F F} (hT : SFT.Filler.IsSmoothFam U T) (hT0 : ∀ y, T 0 0 y = y)
    {f k : E 0 → F 0} (hf : IsScSmooth U f) (hk : IsScSmooth U k) (hfk : ∀ u ∈ U, f u = T u 0 (k u)) (hs : k 0 ∈ F.smooth) : IsCompactOperator (scDeriv U f 0 - scDeriv U (fun u => k u - k 0) 0) := by
  have hd := hU.isScDomain
  have z0 : E.toBase 1 0 ∈ U := by rw [map_zero]; exact h0
  -- the section `u ↦ T_u (k 0)`
  obtain ⟨w, hw⟩ := F.mem_smooth_iff.1 hs 1
  have hws : (w : F.shift 0) ∈ F.shift.smooth := by
    refine (ScScale.mem_smooth_iff _).2 fun m => ?_
    obtain ⟨z, hz⟩ := F.mem_smooth_iff.1 hs (m + 1)
    exact ⟨z, F.toBase_injective 1 ((F.shift_toBase m z).symm.trans (hz.trans hw.symm))⟩
  have hsp : IsScPlus U fun u => T u 0 (k 0) :=
    (IsScPlus.iff_exists hd).2 ⟨_, hT.section_one hU (isScSmooth_const_of_mem_smooth (G := E) hd hws), fun v _ => ((T v).toBase_comm 1 w).trans (congrArg _ hw)⟩
  have hc := isCompactOperator_scDeriv_zero hd h0 hsp
  have hks : IsScSmooth U fun u => k u - k 0 := hk.sub hd (isScSmooth_const_of_mem_smooth (G := E) hd hs)
  have h1 := (SFT.Filler.isStrongBundleMap_family hU hT).scDeriv_fiber_comp hU h0 hks (sub_self _)
  have h2 : scDeriv U (fun u => f u - T u 0 (k 0)) 0 = scDeriv U (fun u => k u - k 0) 0 := by
    have e1 : scDeriv U (fun u => f u - T u 0 (k 0)) 0 = scDeriv U (fun u => T u 0 (k u - k 0)) 0 :=
      scDeriv_eq_of_eqOn_relOpen hU (hf.sub hd (hsp.isScSmooth hd)).isSc1 (hT.section_zero hU hks).isSc1 subset_rfl subset_rfl (fun u hu => (congrArg (· - T u 0 (k 0)) (hfk u hu)).trans (map_sub (T u 0) (k u) (k 0)).symm) z0
    exact e1.trans (h1.trans (ContinuousLinearMap.ext fun v => hT0 _))
  rw [← h2, scDeriv_sub_eq hd hf (hsp.isScSmooth hd) z0, sub_sub_cancel]
  exact hc

end Family

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndBundle ChartData Filler SecCoord RetractBundle SFT.Orientation Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 2. The linearization at the centre -/

section Centre

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₀ : ℝ} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)}

/-- **The linearization of the filled section at the centre and the reading of the section.** For a filled section `f` there is a section `g = Θ' f`, for the change `Θ'` of the target on the necks, which satisfies `IsReadSection`, such that `D(f - s)(0)` and `D(g - g(c))(0)` differ by a compact operator. -/
theorem _root_.SFT.Filler.IsFilledSection.exists_isReadSection_dShift (hf : IsFilledSection Fc D f W s₀) (Fch : FaceChart C Fc D 𝒱₀ 𝒰) (hW : 𝒰 ⊆ W) :
    ∃ (g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W' : Set ((KSrc X 𝒜 h) 0)) (s' : ℝ), IsReadSection Fc D g W' s' ∧
      IsCompactOperator (dShift f Fch.r Fch.𝓜 0 - scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W'} ∩ kquad X 𝒜 h) (fun v => g (kcen X 𝒜 h + v) - g (kcen X 𝒜 h)) 0) := by
  obtain ⟨G⟩ := nonempty_gaugeOps Fc
  obtain ⟨W', w1, S, hS, hd, hg, -⟩ := exists_isReadSection hf G
  refine ⟨_, W', S, hg, ?_⟩
  set g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := fun p => G.tgtInv p 0 (f p) with hgdef
  have hU : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (trU Fch.r) := (trRetr Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem).relOpen
  obtain ⟨hU', hm'⟩ := GaugeOps.isRelOpen_kcen (X := X) (𝒜 := 𝒜) (h := h) hg.isOpen
  set U' : Set ((KSrc X 𝒜 h) 0) := {v | kcen X 𝒜 h + v ∈ W'} ∩ kquad X 𝒜 h with hU'def
  have hV : IsRelOpenInQuadrant (KSrc X 𝒜 h) (kquad X 𝒜 h) (trU Fch.r ∩ U') := by
    obtain ⟨q, O₁, o₁, e₁⟩ := id hU
    obtain ⟨-, O₂, o₂, e₂⟩ := id hU'
    exact ⟨q, O₁ ∩ O₂, o₁.inter o₂, by rw [e₁, e₂, inter_inter_inter_comm, inter_self]⟩
  have z1 : (KSrc X 𝒜 h).toBase 1 0 = 0 := map_zero _
  have hU0 : (0 : (KSrc X 𝒜 h) 0) ∈ trU Fch.r := by
    change kcen X 𝒜 h + 0 ∈ Fch.r.U
    rw [add_zero]; exact Fch.r.retract_subset Fch.cen_mem
  have hU'0 : (0 : (KSrc X 𝒜 h) 0) ∈ U' := ⟨(congrArg (· ∈ W') (add_zero (kcen X 𝒜 h))).mpr hg.cen_mem, fun _ => le_rfl⟩
  have zV : (KSrc X 𝒜 h).toBase 1 0 ∈ trU Fch.r ∩ U' := by rw [z1]; exact ⟨hU0, hU'0⟩
  have fU := hf.isScSmooth_tr hU fun v hv => hW (Fch.dom_sub hv)
  have fV := hf.isScSmooth_tr hV fun v hv => hW (Fch.dom_sub hv.1)
  have gU' := hg.isScSmooth_tr hU' fun v hv => hv.1
  have gV := hg.isScSmooth_tr hV fun v hv => hv.2.1
  have gs : g (kcen X 𝒜 h) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := mem_smooth_kcen hg.smooth hg.cen_mem
  have fs : f (kcen X 𝒜 h + (KSrc X 𝒜 h).toBase 1 0) ∈ ((mapBundle 𝒜 h).sp 2 le_rfl).smooth := by rw [z1, add_zero]; exact mem_smooth_kcen hf.smooth hf.cen_mem
  -- the family of the changes of the target
  have hT : IsSmoothFam (trU Fch.r ∩ U') fun v => G.tgt (kcen X 𝒜 h + v) :=
    (G.isSmoothFam_tgt (isRelOpen_kquad hg.isOpen) fun p hp => (hd p hp).1).comp (isRelOpen_kquad hg.isOpen) hV (GaugeOps.isScSmooth_trans hV kcen_mem_smooth) fun v hv => hm' hv.2
  have k1 := Orientation.isCompactOperator_scDeriv_family hV ⟨hU0, hU'0⟩ hT (fun y => by change G.tgt (kcen X 𝒜 h + 0) 0 y = y; rw [add_zero]; exact (G.tgt_kcen 0 y).1) fV gV
    (fun v hv => (G.tgt_tgtInv hS (hd _ (hm' hv.2)) (f (kcen X 𝒜 h + v))).symm) (by change g (kcen X 𝒜 h + 0) ∈ _; rw [add_zero]; exact gs)
  -- the derivatives do not depend on the domain
  have k2 : dF f (trU Fch.r) 0 = scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r ∩ U') (fun v => f (kcen X 𝒜 h + v)) 0 :=
    scDeriv_eq_of_eqOn_relOpen hV fU.isSc1 fV.isSc1 inter_subset_left subset_rfl (fun _ _ => rfl) zV
  have k3 : scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) U' (fun v => g (kcen X 𝒜 h + v) - g (kcen X 𝒜 h)) 0 = scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) (trU Fch.r ∩ U') (fun v => g (kcen X 𝒜 h + v) - g (kcen X 𝒜 h + 0)) 0 :=
    scDeriv_eq_of_eqOn_relOpen hV (gU'.sub hU'.isScDomain (isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) hU'.isScDomain gs)).isSc1
      (gV.sub hV.isScDomain (isScSmooth_const_of_mem_smooth (G := KSrc X 𝒜 h) hV.isScDomain (by rw [add_zero]; exact gs))).isSc1 inter_subset_right subset_rfl (fun _ _ => by rw [add_zero]) zV
  -- the sc⁺-section
  have k4 := Fch.𝓜.isScPlus_shiftSec Fch.r (kcen_mem_smooth (X := X) (𝒜 := 𝒜) (h := h)) kcen_add_mem Fch.hrO fs
  have k5 := Orientation.isCompactOperator_scDeriv_zero hU.isScDomain hU0 k4
  rw [dShift_eq Fch.𝓜 Fch.hrO fU (by rw [z1]; exact hU0) fs, k2, k3, sub_right_comm]
  exact k1.sub k5

/-- The same for the operator `L₀ = D(f - s)(0)`: it is `D(g - g(c))(0)`, up to a compact operator. -/
theorem _root_.SFT.Filler.IsFilledSection.exists_near_isReadSection (hf : IsFilledSection Fc D f W s₀) (Fch : FaceChart C Fc D 𝒱₀ 𝒰) (hW : 𝒰 ⊆ W) {L₀ : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL₀ : L₀.1 = dShift f Fch.r Fch.𝓜 0) :
    ∃ (S₀ : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)) (g : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0) (W' : Set ((KSrc X 𝒜 h) 0)) (s' : ℝ), Orientation.Near (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) L₀ S₀ ∧ IsReadSection Fc D g W' s' ∧
      S₀.1 = scDeriv (E := KSrc X 𝒜 h) (F := (mapBundle 𝒜 h).sp 2 le_rfl) ({v | kcen X 𝒜 h + v ∈ W'} ∩ kquad X 𝒜 h) (fun v => g (kcen X 𝒜 h + v) - g (kcen X 𝒜 h)) 0 := by
  obtain ⟨g, W', s', hg, hc⟩ := hf.exists_isReadSection_dShift Fch hW
  rw [← hL₀] at hc
  have key : ∀ A : (KSrc X 𝒜 h) 0 →L[ℝ] ((mapBundle 𝒜 h).sp 2 le_rfl) 0, IsCompactOperator (L₀.1 - A) → ∃ S₀ : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0), Orientation.Near (ContinuousLinearEquiv.refl ℝ _) (ContinuousLinearEquiv.refl ℝ _) L₀ S₀ ∧ S₀.1 = A := fun A hA => by
    have h1 : IsCompactOperator (A - L₀.1) := by have := hA.neg; rwa [← ContinuousLinearMap.coe_neg', neg_sub] at this
    have h2 : A.IsFredholm := by have := isFredholm_add_isCompactOperator L₀.2 h1; rwa [add_sub_cancel] at this
    exact ⟨⟨A, h2⟩, Orientation.near_of_isCompact h1, rfl⟩
  obtain ⟨S₀, h1, h2⟩ := key _ hc
  exact ⟨S₀, g, W', s', h1, hg, h2⟩

end Centre

/-! ## 3. The operators of the two floors -/

/-- Two splittings with the same coordinates, for operators with the same values, have the same operator on the slice. -/
theorem Orientation.ShiftSplit.op_eq_of {X F I L : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Fintype I] [Unique I] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]
    {M M' : FredholmOp X F} (s : ShiftSplit M ℝ L) (s' : ShiftSplit M' (I → ℝ) L) (hs : ∀ x, s.toE x = ((s'.toE x).1 default, (s'.toE x).2)) (hM : ∀ x, M.1 x = M'.1 x) (y : L) : s.op.1 y = s'.op.1 y := by
  have h1 : s.incl y = s'.incl y := s.toE.injective ((s.toE_incl y).trans (by rw [hs, s'.toE_incl]; rfl))
  change M.1 (s.incl y) = M'.1 (s'.incl y)
  rw [h1, hM]

section Floors

attribute [local instance] fintypeFreeX

namespace ChartData

set_option maxHeartbeats 1600000

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} [Fintype (endSystem δ X.hB).Γ] [∀ i, Fintype (X.floorPart.sys i).Γ] {D₀ : PunctChoice (endSystem δ X.hB) J X.B.a X.B.u}
  (ho : HasOrbitEnds (endSystem δ X.hB) J X.B.a X.B.u) (pt : ∀ i, (X.floorPart.surf i).S)
  {𝒲 : DomainVar X.Srf.j {x : X.Srf.S | x.2 ∈ (markedPieces X.B X.P x.1).Z} X.𝓕.DefPar} (hs : 𝒲.IsDivided X.floorPart)
  [∀ i, Unique {k // X.isUpper k = i}] {pF : ∀ i, (X.floorPart.sys i).Γ → Prop} [∀ i, DecidablePred (pF i)]
  {K : Type} [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [CompleteSpace K] {Tn : ∀ i, (PartSec 𝒜 h i × ({y // pF i y} → ℝ × ℝ)) ≃L[ℝ] (PartSec 𝒜 h i × K)} {Rn : ∀ i, FredholmOp (PartSec 𝒜 h i × K) (PartForm 𝒜 h i)}

/-- **The operator of a floor in the variables of the gluing** has the values of the operator of the part `partSplit`, if `Bi` are the columns of the variations and of the constants at the free ends and `Rn i` is the operator on the sections and the constants at the interface. -/
theorem partCut_op_eq (i : Bool) {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] (b : ConstraintCut (partConV 𝒜 h D₀ 𝒲 i) Y) {Bi : (𝒲.partV X.floorPart i × ({y // ¬pF i y} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h i}
    (hB : Bi = endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (partVar pt hs i) (pts_part X.floorPart pts_subset_markedB i))
    (hR : ∀ v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 ((Tn i).symm v) = (Rn i).1 v)
    (s : ShiftSplit ((partCut Tn i b).op Bi (Rn i)) ℝ (PartKer D₀ 𝒲 i b)) (hsE : ∀ x, s.toE x = (((partSplit ho pt hs i b).toE x).1 default, ((partSplit ho pt hs i b).toE x).2)) (y : PartKer D₀ 𝒲 i b) :
    s.op.1 (ContinuousLinearEquiv.refl ℝ _ y) = ContinuousLinearEquiv.refl ℝ _ ((partSplit ho pt hs i b).op.1 y) := by
  subst hB
  refine Orientation.ShiftSplit.op_eq_of s (partSplit ho pt hs i b) hsE (fun x => ?_) y
  have h1 := sortConst_plusOp (B := varCol 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (partVar pt hs i) (pts_part X.floorPart pts_subset_markedB i)) (endSplit (pF i)) _
    (floorMapOp_eq 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0) (floorExt_apply 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)) (b.incl x)
  refine Eq.trans ?_ h1
  have h2 := hR (Tn i (endSort 𝒜 (X.floorPart.restr_map h i) (le_refl 2) 0 (pF i) (𝒲.partV X.floorPart i) (b.incl x)).2)
  rw [(Tn i).symm_apply_apply] at h2
  exact congrArg (endVar 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i) (partVar pt hs i) (pts_part X.floorPart pts_subset_markedB i) (endSort 𝒜 (X.floorPart.restr_map h i) (le_refl 2) 0 (pF i) (𝒲.partV X.floorPart i) (b.incl x)).1 + ·) h2.symm

/-! ## 4. The operator at the building is the sum of the two floors -/

variable {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀] (c₀ : ConstraintCut ((X.pointCon 𝒜).conV 𝒜 h D₀ (le_refl 2) 0 X.𝓕.DefPar) X₀)
  {Y₂ Y₁ : Type} [NormedAddCommGroup Y₂] [NormedSpace ℝ Y₂] [CompleteSpace Y₂] [NormedAddCommGroup Y₁] [NormedSpace ℝ Y₁] [CompleteSpace Y₁] (b₂ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 true) Y₂) (b₁ : ConstraintCut (partConV 𝒜 h D₀ 𝒲 false) Y₁)
  [IsEmpty (FloorNode X.B)] (hD : CutVanishes D₀ X.condPts) (ht : X.B.top = 1)
  {Nx : (KSrc X 𝒜 h) 0 →L[ℝ] (KSrc X 𝒜 h) 0} (hNx : ∀ q, Nx (Nx q) = 0) (hNc : IsCompactOperator Nx)
  {C : SecCoord X 𝒜 h} {Fc : FibreChange C} {D : X.CRData} {f : (KSrc X 𝒜 h) 0 → ((mapBundle 𝒜 h).sp 2 le_rfl) 0} {W : Set ((KSrc X 𝒜 h) 0)} {s₀ : ℝ} {𝒱₀ : Set (X.Sp 0)} {𝒰 : Set ((KSrc X 𝒜 h) 0)}

include hNc in
omit [∀ i, Unique {k // X.isUpper k = i}] in
/-- **The linearization at a building with two floors** is, up to a compact operator, the direct sum of `0` on the gluing parameter and of the operators of the two parts, in the coordinates `floorS` with the change `1 + N`. -/
theorem near_floorS_parts (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsFilledSection Fc D f W s₀) (Fch : FaceChart C Fc D 𝒱₀ 𝒰) (hW : 𝒰 ⊆ W) {L₀ : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL₀ : L₀.1 = dShift f Fch.r Fch.𝓜 0) :
    Orientation.Near (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) (twoFloorsF 𝒜 h) L₀ (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp (partSplit ho pt hs true b₂).op (partSplit ho pt hs false b₁).op)) := by
  refine (hf.exists_near_isReadSection Fch hW hL₀).elim fun S₀ H => H.elim fun g H => H.elim fun W' H => H.elim fun s' H => ?_
  have h1 := near_twoFloors_parts ho pt hs c₀ b₂ b₁ ht H.2.1 (rest_smooth hl) hD H.2.2
  exact (Orientation.exists_glue_unip_trans (Orientation.near_refl_trans H.1 h1) hNx hNc).choose

include hNc in
/-- **The operator at the building is the sum of the two floors.** `s₂`, `s₁` are the splittings of the operators of the upper and of the lower floor in the variables of the gluing, with common constants in `K` at the interface, as in `CentreSetup.eventually_varInput`; `L₀` is the linearization at the centre in the chart at the face. In the coordinates `floorS` the operator `L₀` is, up to a compact operator, the direct sum of `0` on `ℝ` and of the operators of the two floors. -/
theorem near_floorS (hl : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (hf : IsFilledSection Fc D f W s₀) (Fch : FaceChart C Fc D 𝒱₀ 𝒰) (hW : 𝒰 ⊆ W) {L₀ : FredholmOp ((KSrc X 𝒜 h) 0) (((mapBundle 𝒜 h).sp 2 le_rfl) 0)} (hL₀ : L₀.1 = dShift f Fch.r Fch.𝓜 0)
    {B₂ : (𝒲.partV X.floorPart true × ({y // ¬pF true y} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h true} {B₁ : (𝒲.partV X.floorPart false × ({y // ¬pF false y} → ℝ × ℝ)) →L[ℝ] PartForm 𝒜 h false}
    (hB₂ : B₂ = endVar 𝒜 (X.floorPart.restr_map h true) (X.floorPart.restr_ends ho true) (X.floorPart.choice D₀ true) (le_refl 2) 0 (pF true) (partVar pt hs true) (pts_part X.floorPart pts_subset_markedB true))
    (hB₁ : B₁ = endVar 𝒜 (X.floorPart.restr_map h false) (X.floorPart.restr_ends ho false) (X.floorPart.choice D₀ false) (le_refl 2) 0 (pF false) (partVar pt hs false) (pts_part X.floorPart pts_subset_markedB false))
    (hR : ∀ i v, (floorExt 𝒜 (X.floorPart.restr_map h i) (X.floorPart.restr_ends ho i) (X.floorPart.choice D₀ i) (le_refl 2) 0 (pF i)).1 ((Tn i).symm v) = (Rn i).1 v)
    {s₂ : ShiftSplit ((partCut Tn true b₂).op B₂ (Rn true)) ℝ (PartKer D₀ 𝒲 true b₂)} {s₁ : ShiftSplit ((partCut Tn false b₁).op B₁ (Rn false)) ℝ (PartKer D₀ 𝒲 false b₁)}
    (hs₂ : ∀ x, s₂.toE x = (((partSplit ho pt hs true b₂).toE x).1 default, ((partSplit ho pt hs true b₂).toE x).2)) (hs₁ : ∀ x, s₁.toE x = (((partSplit ho pt hs false b₁).toE x).1 default, ((partSplit ho pt hs false b₁).toE x).2)) :
    Orientation.Near (floorS ho pt hs c₀ b₂ b₁ hD ht hNx) (twoFloorsF 𝒜 h) L₀ (Orientation.prodOp (Orientation.zK ℝ) (Orientation.prodOp s₂.op s₁.op)) :=
  Orientation.near_twoOps (near_floorS_parts ho pt hs c₀ b₂ b₁ hD ht hNx hNc hl hf Fch hW hL₀) (partCut_op_eq ho pt hs true b₂ hB₂ (hR true) s₂ hs₂) (partCut_op_eq ho pt hs false b₁ hB₁ (hR false) s₁ hs₁)

include pt hs in
omit [∀ i, Unique {k // X.isUpper k = i}] in
/-- The variations of a floor, with the constants at its free ends, have even dimension. -/
theorem even_partVars (i : Bool) : Even (finrank ℝ (𝒲.partV X.floorPart i × ({y // ¬pF i y} → ℝ × ℝ))) := even_partV_free pt hs i

omit [∀ i, Unique {k // X.isUpper k = i}] in
include 𝒜 in
/-- The values of the constraints of a floor have even dimension. -/
theorem even_partCond (i : Bool) : Even (finrank ℝ (∀ z : {z : X.K.pts // X.isUpper (X.floorLev.fl z.1) = i}, RN (X.K.type z.1).d × (Fin (levN X z.1) → ℝ))) := even_partN X 𝒜 i

end ChartData

end Floors

end SFT

/-! The statements of these theorems are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["exists_isReadSection_dShift", "exists_near_isReadSection", "partCut_op_eq", "near_floorS_parts", "near_floorS", "even_partVars", "even_partCond"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
