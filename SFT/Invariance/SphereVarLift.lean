import SFT.Invariance.SpherePair
import SFT.Invariance.SphereSlide
import SFT.Invariance.SphereKernel
import SFT.Invariance.ConstSphereOnto

/-!
# The variations of the chart with another value on the marked sphere come from variations of the chart

HWZ, *Polyfold and Fredholm Theory* (2021), 1.3 (chain rule), 2.2 (tangent maps); Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8.

Let `X` be a chart which is adapted to the marked sphere and `X_q` the chart whose centre has the value `q` on the sphere. The map `ρ_q` replaces the values on the sphere by `(ℓ, q)`.

* `rep_add_of_zero`: `ρ_q(p + w) = ρ_q(p) + w`, if `w` vanishes on the sphere; `scDeriv_rep_of_zero`: hence `Dρ_q(p) w = w`;
* `eventually_rep_mem_of_chartU`: for a small variation `u` of `X_q` the point `ρ_{q₀}(X_q.var u)` lies in the chart `X`, where `q₀` is the value of the centre of `X`;
* **`exists_var_lift`**: for a variation `u'` of `X_q` whose field vanishes on the sphere there is a variation `v` of `X` with `D(ρ_q ∘ X.var)(0) v = D(X_q.var)(0) u'`, and the derivative of the section in the direction `v` vanishes on the sphere.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Filter Topology Function Metric
open scoped Manifold ContDiff NNRat
open SFT.Fredholm (Ambient tanMap)
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.SBLocalization

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily EndSystem EndSystem.EndBundle Building ChartData SFT.Perturbation SFT.Filler Perturbation.Change

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [T2Space Q]

/-- A map to a space which is given in two ways. -/
theorem isScSmooth_of_heq {F S T : ScBanach} (h : S = T) {W : Set (F 0)} {g : F 0 → S 0} {g' : F 0 → T 0} (hg : HEq g g') (hs : IsScSmooth (E := F) (F := S) W g) :
    IsScSmooth (E := F) (F := T) W g' ∧ ∀ u : F 0, HEq (scDeriv (E := F) (F := S) W g 0 u) (scDeriv (E := F) (F := T) W g' 0 u) := by
  subst h; obtain rfl := eq_of_heq hg; exact ⟨hs, fun _ => HEq.rfl⟩

/-- A smooth point of a space which is given in two ways. -/
theorem mem_smooth_of_heq {S T : ScBanach} (h : S = T) {a : S 0} {b : T 0} (hab : HEq a b) (ha : a ∈ S.smooth) : b ∈ T.smooth := by
  subst h; obtain rfl := eq_of_heq hab; exact ha

omit [T2Space Q] in
/-- The weights at the ends do not depend on the map of the building. -/
theorem endSystem_withMaps {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) : endSystem δ hB' = endSystem δ hB := rfl
omit [T2Space Q] in
seal EndSystem.sp in
/-- The space of the maps does not depend on the map of the building. -/
theorem ZSp_withMaps {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) (N : ℕ) : ZSp δ hB' N = ZSp δ hB N := rfl
omit [T2Space Q] in
seal EndSystem.sp in
/-- The space of the parameters does not depend on the map of the building. -/
theorem GSp_withMaps {I : Type} [Finite I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} (a' : (NodedSurface.sigma Y).S → ℝ) (u' : (NodedSurface.sigma Y).S → Q) (hB : B.IsBuilding 3 (δ.δ 0).δ)
    (hB' : (B.withMaps a' u').IsBuilding 3 (δ.δ 0).δ) (N : ℕ) : GSp δ hB' N = GSp δ hB N := rfl

/-- **A field which vanishes at a point of a free part**: the vector has the value `0` there. -/
theorem ChartData.ev_dVar_eq_zero {X : ChartData δ} {C : Set (NodedSurface.sigma X.Y).S} (hC : IsFreePart X.B C) {u : X.Var 0} {y : (NodedSurface.sigma X.Y).S} (hy : y ∈ C) (hc : X.fldV u y = 0) :
    (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest (X.dVar u).1.2.2) = 0 := by
  have e1 : fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par (X.dVar u).1.2.2) y = 0 := by
    have h2 : (fun m : NPar X.B => stdMap X.𝓕.𝔅 X.L m y) = fun _ => 0 := funext fun m => hC.stdMap_eq_zero X.𝓕.𝔅 X.L m hy
    rw [fldP, h2]; simp
  have e2 : (cvT X.N).symm ((endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest (X.dVar u).1.2.2)) = 0 := by
    rw [← hc, ChartData.fldV, fldA_eq, e1, add_zero]
  exact (cvT X.N).symm.injective (e2.trans (map_zero _).symm)

namespace ChartData.IsSphereChart

variable {X : ChartData δ} {j : Fin (X.B.top + 1)} (hX : X.IsSphereChart j)

/-- The vector `w` has the value `0` on the marked sphere. -/
def ZeroOnSphere (X : ChartData δ) (w : X.Sp 0) : Prop := ∀ y ∈ X.sph, (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest w.1.2.2) = 0

/-- **`ρ_q(p + w) = ρ_q(p) + w`** if `w` vanishes on the sphere. -/
theorem rep_add_of_zero (q : Q) (p : X.Sp 0) {w : X.Sp 0} (hw : ZeroOnSphere X w) : hX.rep q (p + w) = hX.rep q p + w := by
  classical
  have hm : ∀ y ∈ X.sph, mapOf δ X.𝓕.𝔅 X.L X.hB (p + w).1.2.2 y = mapOf δ X.𝓕.𝔅 X.L X.hB p.1.2.2 y := fun y hy => by
    rw [mapOf_eq, mapOf_eq, hX.levelPart.free.stdMap_eq_zero X.𝓕.𝔅 X.L _ hy, hX.levelPart.free.stdMap_eq_zero X.𝓕.𝔅 X.L _ hy]
    refine congrArg (· + 0) (((map_add _ (ZSp.rest p.1.2.2) (ZSp.rest w.1.2.2))).trans ?_)
    rw [hw y hy, add_zero]
  have hl : anchorLevel X.𝓕.𝔅 X.L X.hB X.A (p + w).1.2.2 j = anchorLevel X.𝓕.𝔅 X.L X.hB X.A p.1.2.2 j := by
    unfold anchorLevel
    rw [Finset.sum_congr rfl fun x hx => congrArg Prod.fst (hm x (hX.levelPart.anchor x hx))]
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) rfl
  change replL hX.levelPart X.𝓕.𝔅 X.L q (p + w).1.2.2 = replL hX.levelPart X.𝓕.𝔅 X.L q p.1.2.2 + w.1.2.2
  refine ZSp.ext rfl (EndSystem.ev_injective fun y => ?_)
  refine (ev_replV hX.levelPart.free X.hB _ _ y).trans (Eq.trans ?_ (map_add _ (ZSp.rest (replL hX.levelPart X.𝓕.𝔅 X.L q p.1.2.2)) (ZSp.rest w.1.2.2)).symm)
  rw [replL, ev_replV, hl]
  by_cases hy : y ∈ X.sph
  · rw [if_pos hy, if_pos hy, hw y hy, add_zero]
  · rw [if_neg hy, if_neg hy]; exact map_add _ (ZSp.rest p.1.2.2) (ZSp.rest w.1.2.2)

/-- The operator which sets the map to `0` on the marked sphere. -/
def zeroOp : ScOperator X.Sp X.Sp where
  lvl m := ((ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap ((ContinuousLinearMap.id ℝ _).prodMap ((hX.levelPart.free.exists_cutOp X.hB (ℝ × RN X.N)).choose m)))).prodMap (ContinuousLinearMap.id ℝ _)
  incl_comm m c := Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ((hX.levelPart.free.exists_cutOp X.hB (ℝ × RN X.N)).choose.incl_comm m _)))) rfl

open Classical in
theorem ev_zeroOp (w : X.Sp 0) (y : (NodedSurface.sigma X.Y).S) : (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest (hX.zeroOp 0 w).1.2.2) = (if y ∈ X.sph then (0 : ℝ) else 1) • (endSystem δ X.hB).ev (ℝ × RN X.N) (Nat.le_succ 2) 0 y (ZSp.rest w.1.2.2) :=
  (hX.levelPart.free.exists_cutOp X.hB (ℝ × RN X.N)).choose_spec 0 _ y

theorem zeroOnSphere_zeroOp (w : X.Sp 0) : ZeroOnSphere X (hX.zeroOp 0 w) := fun y hy => by
  classical
  rw [hX.ev_zeroOp, if_pos hy, zero_smul]

theorem zeroOp_eq {w : X.Sp 0} (hw : ZeroOnSphere X w) : hX.zeroOp 0 w = w := by
  classical
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (ZSp.ext rfl (EndSystem.ev_injective fun y => ?_)))) rfl
  rw [hX.ev_zeroOp]
  split_ifs with hy
  · rw [zero_smul, hw y hy]
  · rw [one_smul]

/-- **The derivative of `ρ_q` is the identity on the vectors which vanish on the sphere.** -/
theorem scDeriv_rep_of_zero (q : Q) {c : X.Sp 1} (hc : X.Sp.toBase 1 c ∈ X.Sp.smooth) (hc' : hX.rep q (X.Sp.toBase 1 c) ∈ X.Sp.smooth) {w : X.Sp 0} (hw : ZeroOnSphere X w) :
    scDeriv (E := X.Sp) (F := X.Sp) univ (hX.rep q) c w = w := by
  have hu := isScDomain_univ X.Sp
  have hZ := hX.zeroOp.isScSmooth hu
  have h0 : (0 : X.Sp 1) ∈ X.Sp.lvlSet univ 1 := mem_univ _
  have d0 := (scDeriv_add_const (V := X.Sp) (F := X.Sp) isOpen_univ (mem_univ _) hc hZ w)
  have d1 := (scDeriv_add_const (V := X.Sp) (F := X.Sp) isOpen_univ (mem_univ _) hc' hZ w).2
  have h1 := scDeriv_comp_apply' (relOpen_univ' isOpen_univ) (relOpen_univ' isOpen_univ) d0.1.isSc1 (hX.isScSmooth_rep q).isSc1 (mapsTo_univ _ _) h0 w
  have h2 : levelMap (E := X.Sp) (F := X.Sp) (fun u => hX.zeroOp 0 u + X.Sp.toBase 1 c) 1 (0 : X.Sp 1) = c := levelMap_eq_of_toBase_eq (by rw [map_zero, map_zero, zero_add])
  have h3 : hX.rep q ∘ (fun u => hX.zeroOp 0 u + X.Sp.toBase 1 c) = fun u => hX.zeroOp 0 u + hX.rep q (X.Sp.toBase 1 c) := funext fun u => by
    change hX.rep q (hX.zeroOp 0 u + X.Sp.toBase 1 c) = _
    rw [add_comm, hX.rep_add_of_zero q _ (hX.zeroOnSphere_zeroOp u), add_comm]
  have h4 : scDeriv (E := X.Sp) (F := X.Sp) univ (fun u => hX.zeroOp 0 u) 0 w = w := by
    rw [hX.zeroOp.scDeriv_eq hu h0]; exact hX.zeroOp_eq hw
  rw [h2, h3, d1, d0.2, h4] at h1
  exact h1

/-- The derivative of `ρ_q ∘ g` along a family `g`, in a direction in which the derivative of `g` vanishes on the sphere. -/
theorem scDeriv_rep_comp (q : Q) {F : ScBanach} {W : Set (F 0)} (hW : IsOpen W) (h0 : (0 : F 0) ∈ W) {g : F 0 → X.Sp 0} (hg : IsScSmooth (E := F) (F := X.Sp) W g) (h1 : g 0 ∈ X.Sp.smooth) (h2 : hX.rep q (g 0) ∈ X.Sp.smooth) {u : F 0}
    (hu : ZeroOnSphere X (scDeriv (E := F) (F := X.Sp) W g 0 u)) :
    IsScSmooth (E := F) (F := X.Sp) W (hX.rep q ∘ g) ∧ scDeriv (E := F) (F := X.Sp) W (hX.rep q ∘ g) 0 u = scDeriv (E := F) (F := X.Sp) W g 0 u := by
  have hWd := (relOpen_univ' hW).isScDomain
  have h01 : (0 : F 1) ∈ F.lvlSet W 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  refine ⟨IsScSmooth.comp hWd (isScDomain_univ _) (hX.isScSmooth_rep q) hg (mapsTo_univ _ _), ?_⟩
  have hb : X.Sp.toBase 1 (levelMap (E := F) (F := X.Sp) g 1 0) = g 0 := by
    rw [hg.isSc1.isSc0.toBase_levelMap h01, map_zero]
  have h3 := scDeriv_comp_apply' (F := F) (V := X.Sp) (G := X.Sp) (relOpen_univ' hW) (relOpen_univ' isOpen_univ) hg.isSc1 (hX.isScSmooth_rep q).isSc1 (mapsTo_univ _ _) h01 u
  exact h3.symm.trans (hX.scDeriv_rep_of_zero q (hb.symm ▸ h1) (hb.symm ▸ h2) hu)

omit hX in
/-- **On one floor the derivative of a family of points of the chart** through the centre is the derivative of a variation. -/
theorem exists_dVar_of_family [CompactSpace Q] [HasProperEmbedding E Q] (hs : X.v₀ ∈ (ZSp δ X.hB X.N).smooth) (ht : X.B.top = 0) {F : ScBanach} {W : Set (F 0)} (hW : IsOpen W) (h0 : (0 : F 0) ∈ W) {g : F 0 → X.Sp 0} (hg : IsScSmooth (E := F) (F := X.Sp) W g) (h1 : g 0 = X.center) (hO : ∀ u ∈ W, g u ∈ X.O) (u : F 0) :
    ∃ v : X.Var 0, X.dVar v = scDeriv (E := F) (F := X.Sp) W g 0 u := by
  have hWd := (relOpen_univ' hW).isScDomain
  have h01 : (0 : F 1) ∈ F.lvlSet W 1 := by rw [ScBanach.mem_lvlSet, map_zero]; exact h0
  have hb : X.Sp.toBase 1 (levelMap (E := F) (F := X.Sp) g 1 0) = X.center := by
    rw [hg.isSc1.isSc0.toBase_levelMap h01, map_zero]; exact h1
  obtain ⟨v, hv⟩ := X.exists_ins_eq ht (scDeriv (E := F) (F := X.Sp) W g 0 u)
  refine ⟨v, ?_⟩
  rw [X.dVar_eq hs hb v, hv]
  have h3 := scDeriv_comp_apply' (F := F) (V := X.Sp) (G := X.Sp) (relOpen_univ' hW) X.retr.relOpen hg.isSc1 X.retr.isSc1 (fun u hu => X.retr.retract_subset (hO u hu)) h01 u
  exact (h3.trans (scDeriv_congr hWd hg.isSc1 (fun u hu => (X.retr.apply_eq_self_of_mem_retract (hO u hu)).symm) h01 u).symm)

variable [CompactSpace Q] [HasProperEmbedding E Q] {q : Q} (hq : ∀ z ∈ X.P, (X.K.type z).lev = none → X.B.u z ≠ q)
  {U : Set ((hX.chart q hq).Sp 0)} (u1 : IsOpen U) (u2 : (hX.chart q hq).center ∈ U) (u3 : (hX.chart q hq).𝓕.IsInvariant (hX.chart q hq).h₀ (hX.chart q hq).hP U) (u4 : U ⊆ (hX.chart q hq).U)

/-- **The points of `X_q` near the centre go to points of `X`** under the map which gives the value `q₀` of the centre of `X` back. -/
theorem eventually_rep_mem_of_chartU {q₀ : Q} (h₀ : hX.rep q₀ X.center = X.center) :
    ∀ᶠ p in 𝓝 (hX.centerS q), p ∈ (hX.chart q hq).O → hX.rep q₀ p ∈ X.O := by
  have hc := hX.continuous_rep q₀
  have hq0 : hX.rep q₀ (hX.centerS q) = X.center := (hX.rep_centerS q q₀).trans h₀
  have hO := ChartData.mem_O_iff.1 X.center_mem
  obtain ⟨W, hW, hWe⟩ := (isRelOpen_tgtDom X.hβ X.𝓕.𝔅 X.R X.hB).2
  have h2 : Continuous fun p => (hX.rep q₀ p).1.2.2 := continuous_snd.comp (continuous_snd.comp (continuous_fst.comp hc))
  have e1 : ∀ᶠ p in 𝓝 (hX.centerS q), hX.rep q₀ p ∈ X.U := hc.continuousAt.eventually (X.isOpen_U.mem_nhds (by rw [hq0]; exact hO.1.1))
  have e2 : ∀ᶠ p in 𝓝 (hX.centerS q), (hX.rep q₀ p).1 ∈ W := (continuous_fst.comp hc).continuousAt.eventually (hW.mem_nhds (by
    change (hX.rep q₀ (hX.centerS q)).1 ∈ W
    rw [hq0]; exact (hWe ▸ hO.1.2.1).1))
  have e3 : ∀ᶠ p in 𝓝 (hX.centerS q), (hX.rep q₀ p).1.2.2 ∈ X.K.dom X.L X.hB := h2.continuousAt.eventually ((Constraints.isOpen_dom (K := X.K) (L := X.L) (hB := X.hB)).mem_nhds (by
    change (hX.rep q₀ (hX.centerS q)).1.2.2 ∈ _
    rw [hq0]; exact hO.1.2.2.1))
  filter_upwards [e1, e2, e3] with (p : X.Sp 0) h3 h4 h5 hp
  obtain ⟨⟨-, g2, g3, g4, g5⟩, g6⟩ := hX.of_mem_chart hq hp
  refine ChartData.mem_O_iff.2 ⟨⟨h3, by rw [hWe]; exact ⟨h4, g2⟩, h5, ?_, ?_⟩, ?_⟩
  · exact (hX.tgt_rep q₀ p).trans (congrArg (fun x : (GSp δ X.hB X.N) 0 => ((p.1.1, p.1.2.1, replL hX.levelPart X.𝓕.𝔅 X.L q₀ x.2.2) : (GSp δ X.hB X.N) 0)) g4)
  · refine Constraints.kap_eq_of_sat h5 (Constraints.sat_replL hX.levelPart q₀ hX.pts_notMem ?_)
    have h6 := Constraints.sat_kap (K := hX.KS) (L := X.L) (hB := X.hB) g3
    rw [g5] at h6
    exact h6
  · exact (anchorLevel_replL hX.levelPart X.𝓕.𝔅 X.L q₀ p.1.2.2).trans g6

include hX in
/-- **If the field of a variation vanishes on the sphere and the sphere is constant, the derivative of the section vanishes on the sphere.** -/
theorem evF_eq_zero_of_fldV (hl : ∀ m, (bld X.hB).IsLevel δ m) {r : ℝ} {q₀ : Q} (ha : ∀ y ∈ X.sph, X.B.a y = r) (hu : ∀ y ∈ X.sph, X.B.u y = q₀) (hcr : ∀ y ∈ X.sph, (bld X.hB).crSection δ y = 0) (K : X.CRData) (𝒜 : Ambient J (emC X.L))
    {u : X.Var 0} (h0 : ∀ y ∈ X.sph, X.fldV u y = 0) {y : X.Srf.S} (hy : y ∈ X.sph) :
    evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 u) = 0 := by
  have hC := hX.isFreeSet
  have hev : ∀ᶠ x in 𝓝 y, x ∈ X.sph := hC.clopen.isOpen.mem_nhds hy
  refine ContinuousLinearMap.ext fun v => (crdL X.N).injective ?_
  rw [evF_scDeriv_on hC K 𝒜 hl (hcr y hy) hy v]
  have hd0 : X.Srf.d (glW X X.center) y = 0 := by
    have h1 : glW X X.center =ᶠ[𝓝 y] fun _ => (r, emC X.L q₀) := hev.mono fun x hx => by
      rw [glW_center_eq (hC.punct x hx)]
      exact congrArg₂ (fun a u => (a, emC X.L u)) (ha x hx) (hu x hx)
    exact h1.mfderiv_eq.trans mfderiv_const
  have hd1 : X.Srf.d (X.fldV u) y = 0 := by
    have h1 : X.fldV u =ᶠ[𝓝 y] fun _ => 0 := hev.mono fun x hx => h0 x hx
    exact h1.mfderiv_eq.trans mfderiv_const
  have h3 : X.defR 𝒜 y v = 0 := by
    rw [defR, hd0]; exact ContinuousLinearMap.ext fun _ => map_zero (𝒜.aK (glW X X.center y).2)
  have h4 : linV (X := X) 𝒜 (X.fldV u) y v = 0 := by
    rw [linV, hd0, hd1]; simp
  have h5 : linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (X.dVar u).1.2.2) y v + X.defR 𝒜 y v (X.dVar u).2 = 0 := by
    rw [h3]; exact (add_zero _).trans h4
  change upC 𝒜.aP 𝒜.aK (glW X X.center y).2 ((1 / 2 : ℝ) • (linV (X := X) 𝒜 (fldA X.𝓕.𝔅 X.L X.v₀ (X.dVar u).1.2.2) y v + X.defR 𝒜 y v (X.dVar u).2)) = _
  rw [h5, smul_zero, map_zero]
  exact (map_zero (crdL X.N)).symm

include hX in
/-- **A family of points through the centre with the value `q`** whose derivative vanishes on the sphere and which becomes a family of points of `X` under `ρ_{q₀}`: the derivative is `D(ρ_q ∘ X.var)(0) v` for a variation `v` of `X` along which the derivative of the section vanishes on the sphere. -/
theorem exists_var_of_family (hl : ∀ m, (bld X.hB).IsLevel δ m) (ht : X.B.top = 0) (K : X.CRData) (𝒜 : Ambient J (emC X.L)) {r : ℝ} {q₀ : Q} (ha : ∀ y ∈ X.sph, X.B.a y = r) (hu : ∀ y ∈ X.sph, X.B.u y = q₀) (hcr : ∀ y ∈ X.sph, (bld X.hB).crSection δ y = 0)
    (q : Q) (hsc' : hX.centerS q ∈ X.Sp.smooth) {F : ScBanach} {W : Set (F 0)} (hW : IsOpen W) (h0 : (0 : F 0) ∈ W) {g : F 0 → X.Sp 0} (hg : IsScSmooth (E := F) (F := X.Sp) W g) (hg0 : g 0 = hX.centerS q) (hO : ∀ u ∈ W, hX.rep q₀ (g u) ∈ X.O) {u : F 0}
    (hw : ZeroOnSphere X (scDeriv (E := F) (F := X.Sp) W g 0 u)) :
    ∃ v : X.Var 0, scDeriv (E := X.Var) (F := X.Sp) X.varDom (fun u => hX.rep q (X.var u)) 0 v = scDeriv (E := F) (F := X.Sp) W g 0 u ∧
      ∀ y ∈ X.sph, evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) = 0 := by
  have hs := ChartData.center_smooth_of_isLevel hl
  obtain ⟨-, hcen⟩ := hX.center_of_const ha hu
  have hq0 : hX.rep q₀ X.center = X.center := by rw [hX.rep_center_eq hcen, sub_self, map_zero, map_zero, add_zero]
  have hsc : X.center ∈ X.Sp.smooth := X.center_smooth hs
  have hc2 : hX.rep q₀ (g 0) = X.center := by rw [hg0]; exact (hX.rep_centerS q q₀).trans hq0
  obtain ⟨g1, g2⟩ := hX.scDeriv_rep_comp q₀ hW h0 hg (hg0.symm ▸ hsc') (hc2.symm ▸ hsc) hw
  obtain ⟨v, hv⟩ := exists_dVar_of_family hs ht hW h0 g1 hc2 hO u
  rw [g2] at hv
  refine ⟨v, ?_, fun y hy => hX.evF_eq_zero_of_fldV hl ha hu hcr K 𝒜 (fun z hz => ?_) hy⟩
  · refine (hX.scDeriv_rep_comp q X.isOpen_varDom X.zero_mem_varDom (X.isScSmooth_var hs) (X.var_zero.symm ▸ hsc) (X.var_zero.symm ▸ hsc') (hv.symm ▸ hw)).2.trans hv
  · have e1 : fldP X.𝓕.𝔅 X.L X.v₀ (ZSp.par (X.dVar v).1.2.2) z = 0 := by
      have h2 : (fun m : NPar X.B => stdMap X.𝓕.𝔅 X.L m z) = fun _ => 0 := funext fun m => hX.levelPart.free.stdMap_eq_zero X.𝓕.𝔅 X.L m hz
      rw [fldP, h2]; simp
    rw [ChartData.fldV, fldA_eq, e1, add_zero, hv]
    exact (congrArg _ (hw z hz)).trans (map_zero _)

/-- The charts `X_q` and `X` have the same parameter space. -/
theorem Sp_chartU : (hX.chartU hq u1 u2 u3 u4).Sp = X.Sp :=
  congrArg (fun G : ScBanach => G.prod (ScBanach.const X.𝓕.DefPar)) (GSp_withMaps (hX.aS q) (hX.uS q) X.hB (hX.hBS q) X.N)

/-- The variation of `X_q` as a map to the parameters of `X`. -/
theorem isScSmooth_var_chartU (hs' : (hX.chartU hq u1 u2 u3 u4).v₀ ∈ (ZSp δ (hX.hBS q) X.N).smooth) :
    IsScSmooth (E := (hX.chartU hq u1 u2 u3 u4).Var) (F := X.Sp) (hX.chartU hq u1 u2 u3 u4).varDom (hX.chartU hq u1 u2 u3 u4).var :=
  (isScSmooth_of_heq (hX.Sp_chartU hq u1 u2 u3 u4) HEq.rfl ((hX.chartU hq u1 u2 u3 u4).isScSmooth_var hs')).1

/-- The derivative of the variation of `X_q` as a map to the parameters of `X`. -/
theorem scDeriv_var_chartU (hs' : (hX.chartU hq u1 u2 u3 u4).v₀ ∈ (ZSp δ (hX.hBS q) X.N).smooth) (u' : (hX.chartU hq u1 u2 u3 u4).Var 0) :
    scDeriv (E := (hX.chartU hq u1 u2 u3 u4).Var) (F := X.Sp) (hX.chartU hq u1 u2 u3 u4).varDom (hX.chartU hq u1 u2 u3 u4).var 0 u' = (hX.chartU hq u1 u2 u3 u4).dVar u' :=
  (eq_of_heq ((isScSmooth_of_heq (hX.Sp_chartU hq u1 u2 u3 u4) HEq.rfl ((hX.chartU hq u1 u2 u3 u4).isScSmooth_var hs')).2 u')).symm

/-- The centre of `X_q` is a smooth point of the parameters of `X`. -/
theorem centerS_smooth (hs' : (hX.chartU hq u1 u2 u3 u4).v₀ ∈ (ZSp δ (hX.hBS q) X.N).smooth) : hX.centerS q ∈ X.Sp.smooth :=
  mem_smooth_of_heq (hX.Sp_chartU hq u1 u2 u3 u4) (a := (hX.chartU hq u1 u2 u3 u4).center) HEq.rfl ((hX.chartU hq u1 u2 u3 u4).center_smooth hs')

/-- **The points `ρ_{q₀}(X_q.var u)`** lie in `X` for `u` near `0`. -/
theorem exists_nhds_rep_var {q₀ : Q} (h₀ : hX.rep q₀ X.center = X.center) (hs' : (hX.chartU hq u1 u2 u3 u4).v₀ ∈ (ZSp δ (hX.hBS q) X.N).smooth) :
    ∃ W : Set ((hX.chartU hq u1 u2 u3 u4).Var 0), IsOpen W ∧ 0 ∈ W ∧ W ⊆ (hX.chartU hq u1 u2 u3 u4).varDom ∧ ∀ u ∈ W, hX.rep q₀ ((hX.chartU hq u1 u2 u3 u4).var u) ∈ X.O := by
  have hv := (hX.chartU hq u1 u2 u3 u4).isScSmooth_var hs'
  have hn := (hX.chartU hq u1 u2 u3 u4).isOpen_varDom.mem_nhds (hX.chartU hq u1 u2 u3 u4).zero_mem_varDom
  have hc := hv.isSc1.isSc0.continuousOn_base.continuousAt hn
  unfold ContinuousAt at hc
  rw [(hX.chartU hq u1 u2 u3 u4).var_zero] at hc
  have h1 := hc.eventually (hX.eventually_rep_mem_of_chartU hq h₀)
  obtain ⟨W, hWs, hW, h0W⟩ := _root_.mem_nhds_iff.1 (inter_mem h1 hn)
  refine ⟨W, hW, h0W, fun _ h => (hWs h).2, fun u hu => (hWs hu).1 ?_⟩
  have h4 := (hX.chartU hq u1 u2 u3 u4).var_mem (hWs hu).2
  rw [show (hX.chartU hq u1 u2 u3 u4).O = (hX.chart q hq).O ∩ U from withU_O u1 u2 u3 u4] at h4
  exact h4.1

omit [HasProperEmbedding E Q] in
/-- A variation of `X_q` whose field vanishes on the sphere. -/
theorem zeroOnSphere_dVar {u' : (hX.chartU hq u1 u2 u3 u4).Var 0} (h0 : ∀ y ∈ X.sph, (hX.chartU hq u1 u2 u3 u4).fldV u' y = 0) : ZeroOnSphere X ((hX.chartU hq u1 u2 u3 u4).dVar u') := by
  intro y hy
  have hf : IsFreePart (hX.chartU hq u1 u2 u3 u4).B X.sph := ⟨hX.levelPart.free.clopen, hX.levelPart.free.punct, hX.levelPart.free.nodal⟩
  have h1 := ChartData.ev_dVar_eq_zero (X := hX.chartU hq u1 u2 u3 u4) hf hy (h0 y hy)
  generalize (hX.chartU hq u1 u2 u3 u4).dVar u' = w at h1 ⊢
  exact h1

/-- **The variations of `X_q` with the field `0` on the sphere come from variations of `X`.** -/
theorem exists_var_lift
    (hl : ∀ m, (bld X.hB).IsLevel δ m) (hs' : (hX.chartU hq u1 u2 u3 u4).v₀ ∈ (ZSp δ (hX.hBS q) X.N).smooth) (ht : X.B.top = 0) (K : X.CRData) (𝒜 : Ambient J (emC X.L)) {r : ℝ} {q₀ : Q}
    (ha : ∀ y ∈ X.sph, X.B.a y = r) (hu : ∀ y ∈ X.sph, X.B.u y = q₀) (hcr : ∀ y ∈ X.sph, (bld X.hB).crSection δ y = 0)
    (u' : (hX.chartU hq u1 u2 u3 u4).Var 0) (h0 : ∀ y ∈ X.sph, (hX.chartU hq u1 u2 u3 u4).fldV u' y = 0) :
    ∃ v : X.Var 0, scDeriv (E := X.Var) (F := X.Sp) X.varDom (fun u => hX.rep q (X.var u)) 0 v = (hX.chartU hq u1 u2 u3 u4).dVar u' ∧
      ∀ y ∈ X.sph, evF 0 y (scDeriv (E := X.Var) (F := X.Fm) X.varDom (fun u => K.s (X.var u)) 0 v) = 0 := by
  obtain ⟨-, hcen⟩ := hX.center_of_const ha hu
  have hq0 : hX.rep q₀ X.center = X.center := by rw [hX.rep_center_eq hcen, sub_self, map_zero, map_zero, add_zero]
  obtain ⟨W, hW, h0W, hWs, hWO⟩ := hX.exists_nhds_rep_var hq u1 u2 u3 u4 hq0 hs'
  have hv' := hX.isScSmooth_var_chartU hq u1 u2 u3 u4 hs'
  have hvW := hv'.of_subset (relOpen_univ' hW).isScDomain hWs
  have hdW := scDeriv_shrink hW hWs h0W hv'.isSc1
  have hw := hX.zeroOnSphere_dVar hq u1 u2 u3 u4 h0
  have hg0 : (hX.chartU hq u1 u2 u3 u4).var 0 = hX.centerS q := (hX.chartU hq u1 u2 u3 u4).var_zero
  have hsc := hX.centerS_smooth hq u1 u2 u3 u4 hs'
  rw [← hX.scDeriv_var_chartU hq u1 u2 u3 u4 hs' u', ← hdW] at hw ⊢
  exact hX.exists_var_of_family hl ht K 𝒜 ha hu hcr q hsc hW h0W hvW hg0 hWO hw

end ChartData.IsSphereChart

end SFT
