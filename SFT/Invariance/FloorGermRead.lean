import SFT.Invariance.FloorGermStab

/-!
# Good and the readings at two germs of the same building

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 14.1 and 18.4; HWZ, *Polyfold and Fredholm Theory* (2021), Section 6.6.

A `GermChange` compares two germs `𝔤`, `𝔤'` over `x` whose parts are the same floors. A split stabilization at `𝔤'` has an image at `𝔤` (`GermChange.isSplitStab`).

* `good_of_split`: for the chart points of a germ, Good for the parts gives Good for the whole; `dg_eq_zero_of_constVec`: one of its hypotheses from `constVec = ⊥`.
* **`GermChange.exists_ops`**: the operators `(f + S₀)'(x)` at the two germs and operators of the parts; Good at both germs, and equal readings of the orientations.
* `IsLawful.orMor_map`, `IsLawful.exists_triv`: a lawful choice of orientations at the parts of the two germs, and at `x` in another trivialization.
* `GermChange.withForm`: the change of the germs does not depend on the functional `ρ`.
* **`GermChange.exists_readings`**: the readings at the two germs for a lawful choice of orientations.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff NNRat
open GWMemoir GWMemoir.General MarkedSurface Polyfold Polyfold.CylinderSobolev
open Polyfold.GroupoidalCategory Polyfold.GCT Polyfold.GroupoidalCategory.BanachFunctor Polyfold.StrongBundle Polyfold.StrongRetr Polyfold.MPolyfold Polyfold.Linearization15

noncomputable section

namespace SFT
open NodedSurface Polyfold.SBLocalization ChartData Building SFT.Perturbation StrongPolyfoldBundle SFT.Orientation

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

/-! ## 1. The stabilization of the whole -/

section Good

universe w

variable {A : SEP.{w}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B : Type} [Fintype B] {xb : B → A.X.PObj.Level 1} {Y : Type} {G : Y → ScBanach} (𝔤 : PartGerm A f x xb G) (hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet)
  {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]

/-- The hypothesis `hc` of `good_of_split` from `constVec = ⊥`. -/
theorem dg_eq_zero_of_constVec (honto : 𝔤.Onto) {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0) (hc : (𝔤.blockData hx hxb honto ρ hρ h0).constVec = ⊥)
    (w : 𝔤.V 0) (h1 : ∀ b, 𝔤.dgb hxb b w = 0) (h2 : ∀ y, 𝔤.dY f y w = 0) : 𝔤.dg hx w = 0 :=
  (Submodule.mem_bot ℝ).1 (hc ▸ Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 (funext h1), LinearMap.mem_ker.2 (funext h2)⟩))

/-- **Good for the parts gives Good for the whole**, for the chart points of a germ. -/
theorem good_of_split (honto : 𝔤.Onto) {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h1 : ∃ t, ρ t ≠ 0) (hc : ∀ w, (∀ b, 𝔤.dgb hxb b w = 0) → (∀ y, 𝔤.dY f y w = 0) → 𝔤.dg hx w = 0) {bu bv : B} (huv : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
    {𝒮 : Stab ↥(𝔤.point hx).T ↥(𝔤.point hx).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤.pointb hxb bu).T ↥(𝔤.pointb hxb bu).K Cu Lu} {𝒮v : Stab ↥(𝔤.pointb hxb bv).T ↥(𝔤.pointb hxb bv).K Cv Lv}
    (h : IsSplitStab (𝔤.dg hx) (ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) (ContinuousLinearMap.pi fun y => 𝔤.val hx y) ρ bu bv 𝒮 𝒮u 𝒮v)
    {S : FredholmOp ↥(𝔤.point hx).T ↥(𝔤.point hx).K} {Su : FredholmOp ↥(𝔤.pointb hxb bu).T ↥(𝔤.pointb hxb bu).K} {Sv : FredholmOp ↥(𝔤.pointb hxb bv).T ↥(𝔤.pointb hxb bv).K}
    (eu : ∀ w, 𝔤.res hx hxb bu (S.1 (𝔤.dg hx w)) = Su.1 (𝔤.dgb hxb bu w)) (ev : ∀ w, 𝔤.res hx hxb bv (S.1 (𝔤.dg hx w)) = Sv.1 (𝔤.dgb hxb bv w)) (hz : ∀ w y, 𝔤.val hx y (S.1 (𝔤.dg hx w)) = 𝔤.dY f y w)
    (gu : 𝒮u.Good Su) (gv : 𝒮v.Good Sv) : 𝒮.Good S := by
  obtain ⟨t, ht⟩ := h1
  refine h.good (Y := LinearMap.pi fun y => (𝔤.dY f y : 𝔤.V 0 →ₗ[ℝ] (G y) 0)) huv hall eu ev (fun w => funext (hz w)) hρ (𝔤.res_val_injective hx hxb) gu gv (honto.exists_variation hx hxb) (fun w a b => hc w (congrFun a) (congrFun b)) (t₁ := (ρ t)⁻¹ • t) ?_
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ ht]

/-- **The image of a split stabilization**, with the operators of the parts: Good for the parts gives Good at both germs, and the readings of the orientations are equal. -/
theorem GermChange.exists_ops {B' : Type} [Fintype B'] {𝔤 : PartGerm A f x xb G} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {xb' : B' → A.X.PObj.Level 1} {Y' : Type} {G' : Y' → ScBanach} {𝔤' : PartGerm A f x xb' G'} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet}
    {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ} {bu bv : B} {bu' bv' : B'} (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv')
    {𝒮 : Stab ↥(𝔤'.point hx).T ↥(𝔤'.point hx).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤'.pointb hxb' bu').T ↥(𝔤'.pointb hxb' bu').K Cu Lu} {𝒮v : Stab ↥(𝔤'.pointb hxb' bv').T ↥(𝔤'.pointb hxb' bv').K Cv Lv} (hF : A.E.IsScFredholmSectionFunctor f) (hsec : A.B.HasScPlusSectionsThrough)
    (honto : 𝔤.Onto) (hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t) (h1 : ∃ t, ρ' t ≠ 0) (hc : ∀ w, (∀ b, 𝔤.dgb hxb b w = 0) → (∀ y, 𝔤.dY f y w = 0) → 𝔤.dg hx w = 0) (huv : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
    (h : IsSplitStab (𝔤.dg hx) (ContinuousLinearMap.pi fun b => 𝔤.dgb hxb b) (ContinuousLinearMap.pi fun b => 𝔤.res hx hxb b) (ContinuousLinearMap.pi fun y => 𝔤.val hx y) ρ bu bv (Δ.stab 𝒮) (Δ.stabu 𝒮u) (Δ.stabv 𝒮v))
    {S₀ : A.Obj → A.W} (hS₀ : A.B.IsScPlusSection S₀) (hz₀ : IsZeroAt A.P (sectionAdd A.P f S₀) (A.X.PObj.levelVal 1 x)) (hv₀ : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∀ y, 𝔤.nY y w (𝔤.c.principal S₀ (𝔤.g w)) = 0)
    {Su' : ↥(𝔤'.pointb hxb' bu').T →L[ℝ] ↥(𝔤'.pointb hxb' bu').K} (hSu' : Su' ∈ (𝔤'.pointb hxb' bu').linSet f) {Sv' : ↥(𝔤'.pointb hxb' bv').T →L[ℝ] ↥(𝔤'.pointb hxb' bv').K} (hSv' : Sv' ∈ (𝔤'.pointb hxb' bv').linSet f)
    (eu' : ∀ w, 𝔤'.res hx hxb' bu' ((𝔤'.point hx).stabT hF.2 hS₀ hz₀ (𝔤'.dg hx w)) = Su' (𝔤'.dgb hxb' bu' w)) (ev' : ∀ w, 𝔤'.res hx hxb' bv' ((𝔤'.point hx).stabT hF.2 hS₀ hz₀ (𝔤'.dg hx w)) = Sv' (𝔤'.dgb hxb' bv' w))
    (gu' : 𝒮u.Good (ptOpr hF.2 (𝔤'.pointb hxb' bu') hSu')) (gv' : 𝒮v.Good (ptOpr hF.2 (𝔤'.pointb hxb' bv') hSv')) :
    ∃ (Su : ↥(𝔤.pointb hxb bu).T →L[ℝ] ↥(𝔤.pointb hxb bu).K) (hSu : Su ∈ (𝔤.pointb hxb bu).linSet f) (Sv : ↥(𝔤.pointb hxb bv).T →L[ℝ] ↥(𝔤.pointb hxb bv).K) (hSv : Sv ∈ (𝔤.pointb hxb bv).linSet f)
      (g : (Δ.stab 𝒮).Good (ptOpr hF.2 (𝔤.point hx) ((𝔤.point hx).stabT_mem_linSet hF.2 hS₀ hz₀ hx))) (gu : (Δ.stabu 𝒮u).Good (ptOpr hF.2 (𝔤.pointb hxb bu) hSu)) (gv : (Δ.stabv 𝒮v).Good (ptOpr hF.2 (𝔤.pointb hxb bv) hSv))
      (g' : 𝒮.Good (ptOpr hF.2 (𝔤'.point hx) ((𝔤'.point hx).stabT_mem_linSet hF.2 hS₀ hz₀ hx))),
      (∀ w, 𝔤.res hx hxb bu ((𝔤.point hx).stabT hF.2 hS₀ hz₀ (𝔤.dg hx w)) = Su (𝔤.dgb hxb bu w)) ∧ (∀ w, 𝔤.res hx hxb bv ((𝔤.point hx).stabT hF.2 hS₀ hz₀ (𝔤.dg hx w)) = Sv (𝔤.dgb hxb bv w)) ∧
      (∀ w y, 𝔤.val hx y ((𝔤.point hx).stabT hF.2 hS₀ hz₀ (𝔤.dg hx w)) = 𝔤.dY f y w) ∧
      (∀ o : Orx f hF.2 (A.X.PObj.levelVal 1 x) hx, Stab.read g (readOr hF.2 hx o ((𝔤.point hx).stabT_mem_linSet hF.2 hS₀ hz₀ hx)) = Stab.read g' (readOr hF.2 hx o ((𝔤'.point hx).stabT_mem_linSet hF.2 hS₀ hz₀ hx))) ∧
      (∀ (o' : Orx f hF.2 (A.X.PObj.levelVal 1 (xb' bu')) (hxb' bu')) (o : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bu)) (hxb bu)), A.E.orMor hF hsec Δ.σu Δ.srcu Δ.tgtu (hxb' bu') (hxb bu) o' = o → Stab.read gu (readOr hF.2 (hxb bu) o hSu) = Stab.read gu' (readOr hF.2 (hxb' bu') o' hSu')) ∧
      ∀ (o' : Orx f hF.2 (A.X.PObj.levelVal 1 (xb' bv')) (hxb' bv')) (o : Orx f hF.2 (A.X.PObj.levelVal 1 (xb bv)) (hxb bv)), A.E.orMor hF hsec Δ.σv Δ.srcv Δ.tgtv (hxb' bv') (hxb bv) o' = o → Stab.read gv (readOr hF.2 (hxb bv) o hSv) = Stab.read gv' (readOr hF.2 (hxb' bv') o' hSv') := by
  have e₀ := fun t => ChartPoint.stabT_transferT (p := 𝔤'.point hx) (𝔤.point hx) hF.2 hS₀ hz₀ t
  obtain ⟨Su, hSu, a1, a2, a3⟩ := Δ.exists_u (𝒮u := 𝒮u) hF hsec hSu'
  obtain ⟨Sv, hSv, b1, b2, b3⟩ := Δ.exists_v (𝒮v := 𝒮v) hF hsec hSv'
  have c1 := Δ.related_u e₀ a1 eu'
  have c2 := Δ.related_v e₀ b1 ev'
  have c3 := fun w y => 𝔤.val_stabT hx hF.2 hS₀ hz₀ hv₀ w y
  have gu := a2.2 gu'
  have gv := b2.2 gv'
  have h4 : ∃ t, ρ t ≠ 0 := by
    obtain ⟨t, ht⟩ := h1
    exact ⟨(𝔤'.point hx).transferT (𝔤.point hx) t, by rw [Δ.ρ_eq]; exact mul_ne_zero Δ.c_pos.ne' ht⟩
  have g := good_of_split 𝔤 hx hxb honto hρ h4 hc huv hall h (S := ptOpr hF.2 (𝔤.point hx) ((𝔤.point hx).stabT_mem_linSet hF.2 hS₀ hz₀ hx)) (Su := ptOpr hF.2 (𝔤.pointb hxb bu) hSu) (Sv := ptOpr hF.2 (𝔤.pointb hxb bv) hSv) c1 c2 c3 gu gv
  have g' := (Δ.good_iff (hf := hF.2) (hS' := (𝔤'.point hx).stabT_mem_linSet hF.2 hS₀ hz₀ hx) (hS := (𝔤.point hx).stabT_mem_linSet hF.2 hS₀ hz₀ hx) e₀).1 g
  exact ⟨Su, hSu, Sv, hSv, g, gu, gv, g', c1, c2, c3, fun o => Δ.read_eq e₀ o g g', fun o' o ho => a3 o' o ho gu gu', fun o' o ho => b3 o' o ho gv gv'⟩

end Good

/-! ## 2. Lawful choices of orientations -/

section Floors

variable [CompactSpace Q] [HasProperEmbedding E Q] {R : CRRep δ} {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {x : R.S.A.X.PObj.Level 1}

section Deco

variable {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough} {par : orbits H → ZMod 2} {bp : orbits H → Q} {o : DecoOrientation hF bp} (ho : IsLawful hsec par o)
include ho

/-- **The orientation of a part** is carried by the morphism `σ : x' → x_b`, for the isomorphism `f' : u → x'` followed by `σ`. -/
theorem IsLawful.orMor_map {x' y : R.S.A.X.PObj.Level 1} (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 y)) {σ : R.S.A.Mor} (h1 : R.S.A.X.src σ = R.S.A.X.PObj.levelVal 1 x') (h2 : R.S.A.X.tgt σ = R.S.A.X.PObj.levelVal 1 y)
    (hs' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (hs : R.S.A.X.PObj.levelVal 1 y ∈ R.S.A.X.PObj.smoothSet) {β : Building H 3 (δ.δ 0).δ} (f' : Building.Iso β (T'.bld (R.S.A.X.PObj.levelVal 1 x'))) (d : Deco bp β) :
    R.S.A.E.orMor hF hsec σ h1 h2 hs' hs (o x' T' (d.map f') hs') = o y T (d.map (f'.trans (ChartTriv.morIso (T := T') (T' := T) σ h1 h2 T'.mem T.mem))) hs := by
  refine ho.act T' T σ h1 h2 _ _ hs' hs ⟨?_, ?_, fun z hz => ?_⟩
  · exact (List.map_map (f := f'.φ.φ) (l := d.N)).symm
  · exact (List.map_map (f := f'.φ.φ) (l := d.P)).symm
  · obtain ⟨y, rfl⟩ : ∃ y, f'.φ.φ y = z := ⟨_, f'.φ.φ.apply_symm_apply z⟩
    refine ⟨1, one_pos, ?_⟩
    rw [one_smul, Deco.map_ray]
    exact (Deco.map_ray (f'.trans _) d y).trans (DFunLike.congr_fun (NodedSurface.Iso.D_trans f'.φ _ y) (d.ray y))

/-- **The orientation at `x` in another trivialization**: a decoration `e'` over `T'` has an image over `T` with the same orientation and the same orbits. -/
theorem IsLawful.exists_triv (T' T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) (e' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))) :
    ∃ e : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x)), (e.N.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e'.N.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit ∧ e.P.map (T.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit = e'.P.map (T'.bld (R.S.A.X.PObj.levelVal 1 x)).data.orbit) ∧ o x T e hs = o x T' e' hs := by
  have h1 := R.S.A.X.src_unit (R.S.A.X.PObj.levelVal 1 x)
  have h2 := R.S.A.X.tgt_unit (R.S.A.X.PObj.levelVal 1 x)
  have h3 := Deco.Along.map (ChartTriv.morIso (T := T') (T' := T) _ h1 h2 T'.mem T.mem) e'
  refine ⟨_, h3.orbits, ?_⟩
  have h4 := ho.act T' T _ h1 h2 e' _ hs hs h3
  rw [R.S.A.E.orMor_unit hF hsec rfl _ _ hs] at h4
  exact h4.symm

end Deco

/-! ## 3. The readings at the two germs -/

section Image

variable {𝒥 𝒥' : Type} [Fintype 𝒥] [Fintype 𝒥'] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1} {Y Y' : Type} {G₁ : Y → ScBanach} {G₁' : Y' → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁} {𝔤' : PartGerm R.S.A R.F x xb' G₁'} {bv bu : 𝒥} {bv' bu' : 𝒥'}
  {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} {hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet} {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hys).T →L[ℝ] ℝ}
  (T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))) (Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b)))
  {Cu Cv Lu Lv : Type*} [NormedAddCommGroup Cu] [NormedSpace ℝ Cu] [FiniteDimensional ℝ Cu] [CompleteSpace Cu] [NormedAddCommGroup Lu] [NormedSpace ℝ Lu] [FiniteDimensional ℝ Lu] [CompleteSpace Lu] [NormedAddCommGroup Cv] [NormedSpace ℝ Cv] [FiniteDimensional ℝ Cv] [CompleteSpace Cv] [NormedAddCommGroup Lv] [NormedSpace ℝ Lv] [FiniteDimensional ℝ Lv] [CompleteSpace Lv]
  {𝒮 : Stab ↥(𝔤'.point hys).T ↥(𝔤'.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)} {𝒮u : Stab ↥(𝔤'.pointb hyb' bu').T ↥(𝔤'.pointb hyb' bu').K Cu Lu} {𝒮v : Stab ↥(𝔤'.pointb hyb' bv').T ↥(𝔤'.pointb hyb' bv').K Cv Lv}
  (hF : R.S.A.E.IsScFredholmSectionFunctor R.F) (hsec : R.S.A.B.HasScPlusSectionsThrough) {par : orbits H → ZMod 2} {bp : orbits H → Q}

/-- The same change of the germs for another functional `ρ₁`. -/
def GermChange.withForm (Δ : GermChange 𝔤 𝔤' hys hyb hyb' ρ ρ' bu bv bu' bv') {ρ₁ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {c₁ : ℝ} (h1 : 0 < c₁) (h2 : ∀ t, ρ₁ ((𝔤'.point hys).transferT (𝔤.point hys) t) = c₁ * ρ' t) : GermChange 𝔤 𝔤' hys hyb hyb' ρ₁ ρ' bu bv bu' bv' :=
  ⟨Δ.j, Δ.σu, Δ.srcu, Δ.tgtu, Δ.σv, Δ.srcv, Δ.tgtv, Δ.dg_eq, Δ.dgb_u, Δ.dgb_v, Δ.res_u, Δ.res_v, c₁, h1, h2⟩

/-- **The operators and the readings at two germs**, for the orientations of a lawful choice; `v`, `u` are any two buildings. The isomorphisms of the floors are composed with those of the morphisms `σ_u`, `σ_v` of the change. -/
theorem GermChange.exists_readings {v u : Building H 3 (δ.δ 0).δ} (Δ : GermChange 𝔤 𝔤' hys hyb hyb' ρ ρ' bu bv bu' bv') (hρ : ∀ t, ρ t = 0 ↔ ∃ w, 𝔤.dg hys w = t) (h1 : ∃ t, ρ' t ≠ 0) (huv : bu ≠ bv) (hall : ∀ b, b = bu ∨ b = bv)
    (honto : 𝔤.Onto) (hc : ∀ w, (∀ b, 𝔤.dgb hyb b w = 0) → (∀ y, 𝔤.dY R.F y w = 0) → 𝔤.dg hys w = 0)
    (h2 : IsSplitStab (𝔤.dg hys) (ContinuousLinearMap.pi fun b => 𝔤.dgb hyb b) (ContinuousLinearMap.pi fun b => 𝔤.res hys hyb b) (ContinuousLinearMap.pi fun y => 𝔤.val hys y) ρ bu bv (Δ.stab 𝒮) (Δ.stabu 𝒮u) (Δ.stabv 𝒮v))
    {S₀ : R.S.A.Obj → R.S.A.W} (hS₀ : R.S.A.B.IsScPlusSection S₀) (hz₀ : IsZeroAt R.S.A.P (sectionAdd R.S.A.P R.F S₀) (R.S.A.X.PObj.levelVal 1 x)) (hv₀ : ∀ᶠ w in 𝓝 (0 : 𝔤.V 0), ∀ y, 𝔤.nY y w (𝔤.c.principal S₀ (𝔤.g w)) = 0)
    {Su' : ↥(𝔤'.pointb hyb' bu').T →L[ℝ] ↥(𝔤'.pointb hyb' bu').K} (hSu' : Su' ∈ (𝔤'.pointb hyb' bu').linSet R.F) {Sv' : ↥(𝔤'.pointb hyb' bv').T →L[ℝ] ↥(𝔤'.pointb hyb' bv').K} (hSv' : Sv' ∈ (𝔤'.pointb hyb' bv').linSet R.F)
    (eu' : ∀ w, 𝔤'.res hys hyb' bu' ((𝔤'.point hys).stabT hF.2 hS₀ hz₀ (𝔤'.dg hys w)) = Su' (𝔤'.dgb hyb' bu' w)) (ev' : ∀ w, 𝔤'.res hys hyb' bv' ((𝔤'.point hys).stabT hF.2 hS₀ hz₀ (𝔤'.dg hys w)) = Sv' (𝔤'.dgb hyb' bv' w))
    (gu' : 𝒮u.Good (ptOpr hF.2 (𝔤'.pointb hyb' bu') hSu')) (gv' : 𝒮v.Good (ptOpr hF.2 (𝔤'.pointb hyb' bv') hSv')) :
    ∃ (𝒮₁ : Stab ↥(𝔤.point hys).T ↥(𝔤.point hys).K (Cu × Cv) ((Lu × Lv) × ℝ)) (𝒮u₁ : Stab ↥(𝔤.pointb hyb bu).T ↥(𝔤.pointb hyb bu).K Cu Lu) (𝒮v₁ : Stab ↥(𝔤.pointb hyb bv).T ↥(𝔤.pointb hyb bv).K Cv Lv)
      (Su : ↥(𝔤.pointb hyb bu).T →L[ℝ] ↥(𝔤.pointb hyb bu).K) (hSu : Su ∈ (𝔤.pointb hyb bu).linSet R.F) (Sv : ↥(𝔤.pointb hyb bv).T →L[ℝ] ↥(𝔤.pointb hyb bv).K) (hSv : Sv ∈ (𝔤.pointb hyb bv).linSet R.F)
      (g : 𝒮₁.Good (ptOpr hF.2 (𝔤.point hys) ((𝔤.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys))) (gu : 𝒮u₁.Good (ptOpr hF.2 (𝔤.pointb hyb bu) hSu)) (gv : 𝒮v₁.Good (ptOpr hF.2 (𝔤.pointb hyb bv) hSv)) (g' : 𝒮.Good (ptOpr hF.2 (𝔤'.point hys) ((𝔤'.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys))),
      IsSplitStab (𝔤.dg hys) (ContinuousLinearMap.pi fun b => 𝔤.dgb hyb b) (ContinuousLinearMap.pi fun b => 𝔤.res hys hyb b) (ContinuousLinearMap.pi fun y => 𝔤.val hys y) ρ bu bv 𝒮₁ 𝒮u₁ 𝒮v₁ ∧
      (∀ w, 𝔤.res hys hyb bu ((𝔤.point hys).stabT hF.2 hS₀ hz₀ (𝔤.dg hys w)) = Su (𝔤.dgb hyb bu w)) ∧ (∀ w, 𝔤.res hys hyb bv ((𝔤.point hys).stabT hF.2 hS₀ hz₀ (𝔤.dg hys w)) = Sv (𝔤.dgb hyb bv w)) ∧
      (∀ w y, 𝔤.val hys y ((𝔤.point hys).stabT hF.2 hS₀ hz₀ (𝔤.dg hys w)) = 𝔤.dY R.F y w) ∧
      ∀ {o : DecoOrientation hF bp}, IsLawful hsec par o → (∀ (e₁ : Deco bp (T.bld (R.S.A.X.PObj.levelVal 1 x))) (e' : Deco bp (T'.bld (R.S.A.X.PObj.levelVal 1 x))), o x T e₁ hys = o x T' e' hys → Stab.read g (readOr hF.2 hys (o x T e₁ hys) ((𝔤.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys)) = Stab.read g' (readOr hF.2 hys (o x T' e' hys) ((𝔤'.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys))) ∧
        (∀ (fu' : Building.Iso u ((Tb' bu').bld (R.S.A.X.PObj.levelVal 1 (xb' bu')))) (d' : Deco bp u), Stab.read gu (readOr hF.2 (hyb bu) (o (xb bu) (Tb bu) (d'.map (fu'.trans (ChartTriv.morIso (T := Tb' bu') (T' := Tb bu) Δ.σu Δ.srcu Δ.tgtu (Tb' bu').mem (Tb bu).mem))) (hyb bu)) hSu) = Stab.read gu' (readOr hF.2 (hyb' bu') (o (xb' bu') (Tb' bu') (d'.map fu') (hyb' bu')) hSu')) ∧
        ∀ (fv' : Building.Iso v ((Tb' bv').bld (R.S.A.X.PObj.levelVal 1 (xb' bv')))) (d : Deco bp v), Stab.read gv (readOr hF.2 (hyb bv) (o (xb bv) (Tb bv) (d.map (fv'.trans (ChartTriv.morIso (T := Tb' bv') (T' := Tb bv) Δ.σv Δ.srcv Δ.tgtv (Tb' bv').mem (Tb bv).mem))) (hyb bv)) hSv) = Stab.read gv' (readOr hF.2 (hyb' bv') (o (xb' bv') (Tb' bv') (d.map fv') (hyb' bv')) hSv') := by
  have h4 := Δ.exists_ops (𝒮 := 𝒮) (𝒮u := 𝒮u) (𝒮v := 𝒮v) hF hsec honto hρ h1 hc huv hall h2 hS₀ hz₀ hv₀ hSu' hSv' eu' ev' gu' gv'
  refine h4.elim fun Su h4 => h4.elim fun hSu h4 => h4.elim fun Sv h4 => h4.elim fun hSv h4 => h4.elim fun g h4 => h4.elim fun gu h4 => h4.elim fun gv h4 => h4.elim fun g' h4 => ?_
  refine ⟨Δ.stab 𝒮, Δ.stabu 𝒮u, Δ.stabv 𝒮v, Su, hSu, Sv, hSv, g, gu, gv, g', h2, h4.1, h4.2.1, h4.2.2.1, fun {o} ho => ⟨fun e₁ e' h => ?_, fun fu' d' => ?_, fun fv' d => ?_⟩⟩
  · exact (congrArg (fun q => Stab.read g (readOr hF.2 hys q ((𝔤.point hys).stabT_mem_linSet hF.2 hS₀ hz₀ hys))) h).trans (h4.2.2.2.1 _)
  · exact h4.2.2.2.2.1 _ _ (ho.orMor_map (Tb' bu') (Tb bu) Δ.srcu Δ.tgtu (hyb' bu') (hyb bu) fu' d')
  · exact h4.2.2.2.2.2 _ _ (ho.orMor_map (Tb' bv') (Tb bv) Δ.srcv Δ.tgtv (hyb' bv') (hyb bv) fv' d)

end Image

end Floors

end SFT
