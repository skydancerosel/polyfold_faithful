import SFT.Orientation.GermRelatedAt
import SFT.Orientation.GermInputs
import SFT.Orientation.FloorIsoGerm
import SFT.Orientation.PointOrientation
import SFT.Invariance.FaceAllFloors

/-!
# The inputs of the sign rule for two germs of variations with the same floors

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8.1, 14.1 and §18.3–18.4; Hofer–Wysocki–Zehnder, *Polyfold and Fredholm Theory* (arXiv 1707.08941), Definition 12.5.2.

Let `Δ` be a change of germs (`GermChange`) from `𝔤'` to `𝔤`, let `S`, `S_b` and `S'`, `S_b'` be operators for `𝔤` and `𝔤'` which correspond to each other by the transition at `x` and by the morphisms `σ_u`, `σ_v` of `Δ`, and let the orientations correspond in the same way.

* `glue_prod_right`: the change of the first summand of `T ⊕ C`.
* **`GermChange.blockInputs`**: the inputs `BlockInputs` for `𝔤'` give the inputs for `𝔤`. All numbered inputs are carried together: the coordinates of the floors and of the cylinders, the path, the necks and the signs.
* **`conjOr_limDeco`**: the orientations `limDeco` at an object over a floor and at its image under a morphism, for the decorations given by isomorphisms of the floor which differ by the morphism.
* **`GermChange.blockInputs_limDeco`**: `GermChange.blockInputs` for these orientations and the isomorphisms of the floors which belong to the germs (`IsFloorIso`).
* **`FaceSetup.germInputsAt_of_own`**: the statement `GermInputsAt` for any germ `𝔤` whose parts are the floors follows from the inputs at the germ of one system of compatible charts, seen from its centre. The inputs there are a hypothesis of the theorem.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Module
open scoped Manifold ContDiff
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.SBLocalization SFT.Orientation

noncomputable section

namespace SFT

/-! ## 1. The change of a summand -/

section Summand

variable {E F E' F' C D L K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']
  [NormedAddCommGroup C] [NormedSpace ℝ C] [CompleteSpace C] [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D] [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L] [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K]
  {T' : FredholmOp E' F'} {T : FredholmOp E F} {S : FredholmOp L K} {Cu : FredholmOp C D} {A : E' ≃L[ℝ] E} {Γ : F' ≃L[ℝ] F} {Au : L ≃L[ℝ] (E' × C)} {Gu : K ≃L[ℝ] (F' × D)}

/-- **The change of the first summand**: coordinates in which `S` is near `T' ⊕ C`, followed by `(A, Γ)` on the first summand. -/
theorem glue_prod_right (e : ∀ v, T.1 (A v) = Γ (T'.1 v)) (nu : Orientation.Near Au Gu S (Orientation.prodOp T' Cu)) {o : Orientation.Or S} {ou' : Orientation.Or T'} {o₁ : Orientation.Or Cu} {m : ℕ} (h : Orientation.glue nu o = Orientation.sgn m (Orientation.sumRay ou' o₁)) :
    ∃ n : Orientation.Near (Au.trans (A.prodCongr (ContinuousLinearEquiv.refl ℝ C))) (Gu.trans (Γ.prodCongr (ContinuousLinearEquiv.refl ℝ D))) S (Orientation.prodOp T Cu), Orientation.glue n o = Orientation.sgn m (Orientation.sumRay (Orientation.conjOr A Γ e ou') o₁) := by
  have n1 : Orientation.Near A Γ T' T := Orientation.near_of_eq e
  have n2 := n1.sum (Orientation.near_id Cu)
  refine ⟨nu.trans n2, ?_⟩
  rw [← Orientation.glue_glue nu n2, h, Orientation.glue_sgn, Orientation.glue_sum n1 (Orientation.near_id Cu), Orientation.glue_refl, Orientation.glue_eq_conjOr n1 e]

end Summand

/-! ## 2. The inputs -/

namespace GermChange

universe u

variable {A : SEP.{u}} {f : A.Obj → A.W} {x : A.X.PObj.Level 1} {B B' : Type} [Fintype B] [Fintype B'] {xb : B → A.X.PObj.Level 1} {xb' : B' → A.X.PObj.Level 1} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach}
  {𝔤 : PartGerm A f x xb G} {𝔤' : PartGerm A f x xb' G'} {hx : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet} {hxb : ∀ b, A.X.PObj.levelVal 1 (xb b) ∈ A.X.PObj.smoothSet} {hxb' : ∀ b, A.X.PObj.levelVal 1 (xb' b) ∈ A.X.PObj.smoothSet}
  {ρ : ↥(𝔤.point hx).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hx).T →L[ℝ] ℝ} {bu bv : B} {bu' bv' : B'} (Δ : GermChange 𝔤 𝔤' hx hxb hxb' ρ ρ' bu bv bu' bv')

set_option maxHeartbeats 1600000 in
/-- **The inputs for `𝔤'` give the inputs for `𝔤`.** `T'`, `T_u'`, `T_v'` are the operators along `𝔤'` which correspond to `T`, `T_u`, `T_v`, and the orientations correspond in the same way. -/
theorem blockInputs {honto : 𝔤.Onto} {honto' : 𝔤'.Onto} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hx v = t} {hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hx v = t} {h0 : ∀ v, 𝔤.dg hx v = 0 → ∀ b, 𝔤.dgb hxb b v = 0} {h0' : ∀ v, 𝔤'.dg hx v = 0 → ∀ b, 𝔤'.dgb hxb' b v = 0} (hall' : ∀ b, b = bu' ∨ b = bv')
    {T : FredholmOp ↥(𝔤.point hx).T ↥(𝔤.point hx).K} {T' : FredholmOp ↥(𝔤'.point hx).T ↥(𝔤'.point hx).K} {Tu : FredholmOp ↥(𝔤.pointb hxb bu).T ↥(𝔤.pointb hxb bu).K} {Tu' : FredholmOp ↥(𝔤'.pointb hxb' bu').T ↥(𝔤'.pointb hxb' bu').K} {Tv : FredholmOp ↥(𝔤.pointb hxb bv).T ↥(𝔤.pointb hxb bv).K} {Tv' : FredholmOp ↥(𝔤'.pointb hxb' bv').T ↥(𝔤'.pointb hxb' bv').K}
    (e : ∀ t, T.1 ((𝔤'.point hx).transferT (𝔤.point hx) t) = (𝔤'.point hx).transferK (𝔤.point hx) (T'.1 t)) (e' : ∀ t, T'.1 ((𝔤.point hx).transferT (𝔤'.point hx) t) = (𝔤.point hx).transferK (𝔤'.point hx) (T.1 t)) (eu : ∀ t, Tu.1 (Δ.Tu t) = Δ.Ku (Tu'.1 t)) (ev : ∀ t, Tv.1 (Δ.Tv t) = Δ.Kv (Tv'.1 t))
    {ox : Orientation.Or T} {ou : Orientation.Or Tu} {ov : Orientation.Or Tv} {ox' : Orientation.Or T'} {ou' : Orientation.Or Tu'} {ov' : Orientation.Or Tv'} (hox : Orientation.conjOr ((𝔤.point hx).transferT (𝔤'.point hx)) ((𝔤.point hx).transferK (𝔤'.point hx)) e' ox = ox') (hou : Orientation.conjOr Δ.Tu Δ.Ku eu ou' = ou) (hov : Orientation.conjOr Δ.Tv Δ.Kv ev ov' = ov)
    {r : ℚ} (H : BlockInputs (XX := fun b => ↥(𝔤'.pointb hxb' b).T) (WW := fun b => ↥(𝔤'.pointb hxb' b).K) (𝔤'.blockData hx hxb' honto' ρ' hρ' h0') bu' bv' T' Tu' Tv' ox' ou' ov' r) :
    BlockInputs (XX := fun b => ↥(𝔤.pointb hxb b).T) (WW := fun b => ↥(𝔤.pointb hxb b).K) (𝔤.blockData hx hxb honto ρ hρ h0) bu bv T Tu Tv ox ou ov r := by
  subst hou hov hox
  obtain ⟨nT, hV, hN, M, h₀, hw, ha, hop, hΘ, ho, hfl, hQ, nu, nv, iu, iv, h₂, h₁, hρ₀, hcoord, hr⟩ := H
  obtain ⟨nu', k₂⟩ := glue_prod_right eu nu h₂
  obtain ⟨nv', k₁⟩ := glue_prod_right ev nv h₁
  have n : Orientation.Near ((𝔤.point hx).transferT (𝔤'.point hx)) ((𝔤.point hx).transferK (𝔤'.point hx)) T T' := Orientation.near_of_eq e'
  refine BlockInputs.of_chart n nT hV hN M h₀ ((congrArg M.map (Orientation.glue_eq_conjOr n e' ox)).trans hw) ha hop hΘ ho hfl hQ nu' nv' iu iv k₂ k₁ (mul_pos Δ.c_pos hρ₀) ?_ hr
  exact Δ.isFloorCoord e hall' (t' := ContinuousLinearEquiv.refl ℝ _) (k' := ContinuousLinearEquiv.refl ℝ _) (fun w => ((𝔤'.point hx).transferT_trans_apply (𝔤.point hx) (𝔤'.point hx) w).trans ((𝔤'.point hx).transferT_self_apply w)) (fun w => ((𝔤'.point hx).transferK_trans_apply (𝔤.point hx) (𝔤'.point hx) w).trans ((𝔤'.point hx).transferK_self_apply w)) hcoord

end GermChange

/-! ## 3. The orientations of the floors -/

section Unique

universe w

variable {A : SEP.{w}} {f : A.Obj → A.W} {x x' : A.Obj} {p : ChartPoint A.B x} {p' : ChartPoint A.B x'}

/-- The operator which corresponds to `S` under `(A, Γ)` is unique, so a statement for one such operator holds for a given one. -/
theorem conjOr_eq_of_exists (hf : A.B.IsScFredholmSection f) {A₀ : ↥p.T ≃L[ℝ] ↥p'.T} {Γ : ↥p.K ≃L[ℝ] ↥p'.K} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) {S' : ↥p'.T →L[ℝ] ↥p'.K} (hS' : S' ∈ p'.linSet f) (e : ∀ t, S' (A₀ t) = Γ (S t))
    {r : Orientation.Or (ptOpr hf p hS)} {r' : ∀ {L : ↥p'.T →L[ℝ] ↥p'.K} (hL : L ∈ p'.linSet f), Orientation.Or (ptOpr hf p' hL)}
    (h : ∃ (S₁ : ↥p'.T →L[ℝ] ↥p'.K) (hS₁ : S₁ ∈ p'.linSet f) (e₁ : ∀ t, S₁ (A₀ t) = Γ (S t)), r' hS₁ = Orientation.conjOr A₀ Γ (T := ptOpr hf p hS) (T' := ptOpr hf p' hS₁) e₁ r) :
    Orientation.conjOr A₀ Γ (T := ptOpr hf p hS) (T' := ptOpr hf p' hS') e r = r' hS' := by
  obtain ⟨S₁, hS₁, e₁, h4⟩ := h
  obtain rfl : S₁ = S' := ContinuousLinearMap.ext fun y => by
    obtain ⟨t, rfl⟩ := A₀.surjective y
    exact (e₁ t).trans (e t).symm
  exact h4.symm

/-- If `S'` corresponds to `S` under the transition from `p'` to `p`, then `S` to `S'` under the one from `p` to `p'`. -/
theorem transfer_symm {x : A.Obj} {p p' : ChartPoint A.B x} {S : ↥p.T →L[ℝ] ↥p.K} {S' : ↥p'.T →L[ℝ] ↥p'.K} (e : ∀ t, S (p'.transferT p t) = p'.transferK p (S' t)) (t : ↥p.T) : S' (p.transferT p' t) = p.transferK p' (S t) := by
  have h1 := e (p.transferT p' t)
  rw [ChartPoint.transferT_trans_apply, ChartPoint.transferT_self_apply] at h1
  rw [h1, ChartPoint.transferK_trans_apply, ChartPoint.transferK_self_apply]

end Unique

section Deco

open GWMemoir GWMemoir.General Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}

/-- **The orientation at an object over a floor and at its image under `σ`.** `f'` is an isomorphism of `w` with the building over `x'`, and `f` is `f'` followed by the one of `σ`. If the operators correspond by `Tσ` and `μ(σ, ·)`, so do the orientations for the decorations `f'_* d` and `f_* d`. -/
theorem conjOr_limDeco {x x' : R.S.A.X.PObj.Level 1} (T : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)) (T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x')) {σ : R.S.A.Mor} (h1 : R.S.A.X.src σ = R.S.A.X.PObj.levelVal 1 x') (h2 : R.S.A.X.tgt σ = R.S.A.X.PObj.levelVal 1 x)
    {w : Building H 3 (δ.δ 0).δ} (d : Deco bp w) {f' : Building.Iso w (T'.bld (R.S.A.X.PObj.levelVal 1 x'))} {f : Building.Iso w (T.bld (R.S.A.X.PObj.levelVal 1 x))} (hf : f = f'.trans (ChartTriv.morIso (T := T') (T' := T) σ h1 h2 T'.mem T.mem))
    (hs' : R.S.A.X.PObj.levelVal 1 x' ∈ R.S.A.X.PObj.smoothSet) (hs : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet) {p' : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x')} {p : ChartPoint R.S.A.B (R.S.A.X.PObj.levelVal 1 x)}
    {S' : ↥p'.T →L[ℝ] ↥p'.K} (hS' : S' ∈ p'.linSet R.F) {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet R.F) (e : ∀ t, S (crossT R.S.A.E σ h1 h2 hs' hs p' p t) = crossK R.S.A.E σ h1 h2 hs' hs p' p (S' t)) :
    Orientation.conjOr (crossT R.S.A.E σ h1 h2 hs' hs p' p) (crossK R.S.A.E σ h1 h2 hs' hs p' p) (T := ptOpr hF.2 p' hS') (T' := ptOpr hF.2 p hS) e (readOr hF.2 hs' (limDeco hd hX hF hft hsec hn hb x' T' (d.map f') hs') hS') = readOr hF.2 hs (limDeco hd hX hF hft hsec hn hb x T (d.map f) hs) hS := by
  subst hf
  have h3 : R.S.A.E.orMor hF hsec σ h1 h2 hs' hs (limDeco hd hX hF hft hsec hn hb x' T' (d.map f') hs') = limDeco hd hX hF hft hsec hn hb x T (d.map (f'.trans (ChartTriv.morIso (T := T') (T' := T) σ h1 h2 T'.mem T.mem))) hs :=
    (limDeco_map (centreContinuous_all hd hX hF hft hsec hn hb) T' T σ h1 h2 (d.map f') hs' hs).trans (congrArg (fun D => limDeco hd hX hF hft hsec hn hb x T D hs) (Building.Deco.map_trans f' _ d).symm)
  have K := readOr_orMor hF hsec h1 h2 hs' hs (limDeco hd hX hF hft hsec hn hb x' T' (d.map f') hs') h3 (p := p') (p' := p) hS'
  exact conjOr_eq_of_exists hF.2 hS' hS e (r' := fun hL => readOr hF.2 hs (limDeco hd hX hF hft hsec hn hb x T (d.map (f'.trans (ChartTriv.morIso (T := T') (T' := T) σ h1 h2 T'.mem T.mem))) hs) hL) K

/-- **The inputs for two germs with the same floors, for the orientations of the decorations.** `f_v`, `f_u` belong to `𝔤` and `f_v'`, `f_u'` to `𝔤'`, for the same isomorphism `Φ` of the joined building. The orientation `o` at `x` is arbitrary. -/
theorem GermChange.blockInputs_limDeco {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1} {𝒥 𝒥' : Type} [Fintype 𝒥] [Fintype 𝒥'] {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1}
    {T T' : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b))} {Y Y' : Type} {G : Y → ScBanach} {G' : Y' → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G} {𝔤' : PartGerm R.S.A R.F x xb' G'} {bv bu : 𝒥} {bv' bu' : 𝒥'}
    {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} {hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet} {ρ : ↥(𝔤.point hys).T →L[ℝ] ℝ} {ρ' : ↥(𝔤'.point hys).T →L[ℝ] ℝ} (Δ : GermChange 𝔤 𝔤' hys hyb hyb' ρ ρ' bu bv bu' bv')
    {honto : 𝔤.Onto} {honto' : 𝔤'.Onto} {hρ : ∀ t, ρ t = 0 ↔ ∃ v, 𝔤.dg hys v = t} {hρ' : ∀ t, ρ' t = 0 ↔ ∃ v, 𝔤'.dg hys v = t} {k0 : ∀ v, 𝔤.dg hys v = 0 → ∀ b, 𝔤.dgb hyb b v = 0} {k0' : ∀ v, 𝔤'.dg hys v = 0 → ∀ b, 𝔤'.dgb hyb' b v = 0} (hall' : ∀ b, b = bu' ∨ b = bv')
    {Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T'.bld (R.S.A.X.PObj.levelVal 1 x))}
    {fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))} {fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))} {fv' : Building.Iso v ((Tb' bv').bld (R.S.A.X.PObj.levelVal 1 (xb' bv')))} {fu' : Building.Iso u ((Tb' bu').bld (R.S.A.X.PObj.levelVal 1 (xb' bu')))}
    (iv : IsFloorIso T (Tb bv) _ _ 0 (VarGermRel 𝔤.toVarGerm bv) (inLow (Φ.trans (trivIso T' T))) fv) (iu : IsFloorIso T (Tb bu) _ _ 1 (VarGermRel 𝔤.toVarGerm bu) (inUpp (Φ.trans (trivIso T' T))) fu)
    (iv' : IsFloorIso T' (Tb' bv') _ _ 0 (VarGermRel 𝔤'.toVarGerm bv') (inLow Φ) fv') (iu' : IsFloorIso T' (Tb' bu') _ _ 1 (VarGermRel 𝔤'.toVarGerm bu') (inUpp Φ) fu')
    (o : Orx R.F hF.2 (R.S.A.X.PObj.levelVal 1 x) hys) {S : ↥(𝔤.point hys).T →L[ℝ] ↥(𝔤.point hys).K} (hS : S ∈ (𝔤.point hys).linSet R.F) {Sb : ∀ b, ↥(𝔤.pointb hyb b).T →L[ℝ] ↥(𝔤.pointb hyb b).K} (hSb : ∀ b, Sb b ∈ (𝔤.pointb hyb b).linSet R.F)
    {S' : ↥(𝔤'.point hys).T →L[ℝ] ↥(𝔤'.point hys).K} (hS' : S' ∈ (𝔤'.point hys).linSet R.F) {Sb' : ∀ b, ↥(𝔤'.pointb hyb' b).T →L[ℝ] ↥(𝔤'.pointb hyb' b).K} (hSb' : ∀ b, Sb' b ∈ (𝔤'.pointb hyb' b).linSet R.F)
    (e₀ : ∀ t, S ((𝔤'.point hys).transferT (𝔤.point hys) t) = (𝔤'.point hys).transferK (𝔤.point hys) (S' t)) (eu : ∀ t, Sb bu (Δ.Tu t) = Δ.Ku (Sb' bu' t)) (ev : ∀ t, Sb bv (Δ.Tv t) = Δ.Kv (Sb' bv' t)) {r : ℚ}
    (H₁ : BlockInputs (XX := fun b => ↥(𝔤'.pointb hyb' b).T) (WW := fun b => ↥(𝔤'.pointb hyb' b).K) (𝔤'.blockData hys hyb' honto' ρ' hρ' k0') bu' bv' (ptOpr hF.2 (𝔤'.point hys) hS') (ptOpr hF.2 (𝔤'.pointb hyb' bu') (hSb' bu')) (ptOpr hF.2 (𝔤'.pointb hyb' bv') (hSb' bv'))
      (readOr hF.2 hys o hS') (readOr hF.2 (hyb' bu') (limDeco hd hX hF hft hsec hn hb (xb' bu') (Tb' bu') (d'.map fu') (hyb' bu')) (hSb' bu')) (readOr hF.2 (hyb' bv') (limDeco hd hX hF hft hsec hn hb (xb' bv') (Tb' bv') (d.map fv') (hyb' bv')) (hSb' bv')) r) :
    BlockInputs (XX := fun b => ↥(𝔤.pointb hyb b).T) (WW := fun b => ↥(𝔤.pointb hyb b).K) (𝔤.blockData hys hyb honto ρ hρ k0) bu bv (ptOpr hF.2 (𝔤.point hys) hS) (ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) (ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv))
      (readOr hF.2 hys o hS) (readOr hF.2 (hyb bu) (limDeco hd hX hF hft hsec hn hb (xb bu) (Tb bu) (d'.map fu) (hyb bu)) (hSb bu)) (readOr hF.2 (hyb bv) (limDeco hd hX hF hft hsec hn hb (xb bv) (Tb bv) (d.map fv) (hyb bv)) (hSb bv)) r := by
  have hΦ := trivIso_trans_trivIso T' T Φ
  have jv : fv = fv'.trans (ChartTriv.morIso (T := Tb' bv') (T' := Tb bv) Δ.σv Δ.srcv Δ.tgtv (Tb' bv').mem (Tb bv).mem) := iv.eq_trans_v Δ (Eq.subst (motive := fun Ψ => IsFloorIso T' (Tb' bv') _ _ 0 (VarGermRel 𝔤'.toVarGerm bv') (inLow Ψ) fv') hΦ.symm iv')
  have ju : fu = fu'.trans (ChartTriv.morIso (T := Tb' bu') (T' := Tb bu) Δ.σu Δ.srcu Δ.tgtu (Tb' bu').mem (Tb bu).mem) := iu.eq_trans_u Δ (Eq.subst (motive := fun Ψ => IsFloorIso T' (Tb' bu') _ _ 1 (VarGermRel 𝔤'.toVarGerm bu') (inUpp Ψ) fu') hΦ.symm iu')
  have e' : ∀ t, S' ((𝔤.point hys).transferT (𝔤'.point hys) t) = (𝔤.point hys).transferK (𝔤'.point hys) (S t) := transfer_symm e₀
  exact Δ.blockInputs hall' (T := ptOpr hF.2 (𝔤.point hys) hS) (T' := ptOpr hF.2 (𝔤'.point hys) hS') (Tu := ptOpr hF.2 (𝔤.pointb hyb bu) (hSb bu)) (Tu' := ptOpr hF.2 (𝔤'.pointb hyb' bu') (hSb' bu')) (Tv := ptOpr hF.2 (𝔤.pointb hyb bv) (hSb bv)) (Tv' := ptOpr hF.2 (𝔤'.pointb hyb' bv') (hSb' bv'))
    e₀ e' eu ev (readOr_transfer hF.2 hys o hS hS' e').symm (conjOr_limDeco (Tb bu) (Tb' bu') Δ.srcu Δ.tgtu d' ju (hyb' bu') (hyb bu) (hSb' bu') (hSb bu) eu) (conjOr_limDeco (Tb bv) (Tb' bv') Δ.srcv Δ.tgtv d jv (hyb' bv') (hyb bv) (hSb' bv') (hSb bv) ev) H₁

end Deco

/-! ## 4. The own germ of compatible charts -/

section Own

open GWMemoir GWMemoir.General Building

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J} [HasProperEmbedding E Q] [CompactSpace Q] {bp : orbits H → Q} {𝔉 : OrbitFrames (δ.δ 0) (2 + 0)}
  {R : CRRep δ} {hd : ⟦R⟧ = dbarJ (buildingsData δ) holdsForSmall_true fibreTransitions} {hX : R.S.A.X.PObj.IsTame} {hF : R.S.A.E.IsScFredholmSectionFunctor R.F} {hft : R.S.A.B.IsScFredholmSectionTame R.F} {hsec : R.S.A.B.HasScPlusSectionsThrough}
  {hn : 2 ≤ n} {hb : 𝔉.IsBased bp}
  {v u : Building H 3 (δ.δ 0).δ} {hv : v.data.top = 0} {hu : u.data.top = 0} {M : PMatching v u} {d : Deco bp v} {d' : Deco bp u} {x : R.S.A.X.PObj.Level 1}
  {𝒥 𝒥' : Type} [Fintype 𝒥] [Fintype 𝒥'] {F : FaceSetup R x 𝒥'} {U : Set (F.X.Var 0)} (G : F.GermDom U) {ι : Type} [Fintype ι] (Λ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) → F.X.Fm 0 →L[ℝ] E2 →L[ℝ] ℝ × (ι → ℝ))
  {u₀ : F.X.Var 0} {hu₀ : u₀ ∈ U} {h₀ : u₀ ∈ F.X.Var.smooth} {xb : 𝒥 → R.S.A.X.PObj.Level 1} {xb' : 𝒥' → R.S.A.X.PObj.Level 1} {hx : R.S.A.X.PObj.levelVal 1 x = (F.germ G Λ).pt u₀} {hxb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) = (F.germ G Λ).ptb b u₀}
  {T T' T₀ : ChartTriv R (R.S.A.X.PObj.levelVal 1 x)} {Tb : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb b))} {Tb' : ∀ b, ChartTriv R (R.S.A.X.PObj.levelVal 1 (xb' b))} {Y : Type} {G₁ : Y → ScBanach} {𝔤 : PartGerm R.S.A R.F x xb G₁}
  {𝔤' : PartGerm R.S.A R.F x xb' fun _ : CylPt (F.T.bld (R.S.A.X.PObj.levelVal 1 x)) => valSp ι} (e : 𝔤'.toVarGerm = F.germShift G Λ hu₀ h₀ hx hxb) {bv bu : 𝒥} {bv' bu' : 𝒥'}
  {hys : R.S.A.X.PObj.levelVal 1 x ∈ R.S.A.X.PObj.smoothSet} {hyb : ∀ b, R.S.A.X.PObj.levelVal 1 (xb b) ∈ R.S.A.X.PObj.smoothSet} (hyb' : ∀ b, R.S.A.X.PObj.levelVal 1 (xb' b) ∈ R.S.A.X.PObj.smoothSet) {e₁ : NumDeco bp (T₀.bld (R.S.A.X.PObj.levelVal 1 x))}
  [ParacompactSpace ((Fin 1 → ℝ) × R.S.A.Obj)] [ParacompactSpace (pullbackSpace R.S.A.P (Prod.snd : (Fin 1 → ℝ) × R.S.A.Obj → R.S.A.Obj))]

/-- The centre belongs to the domain of the chart. -/
theorem FaceSetup.center_ins_mem (γ : F.X.OpenPath U) (h0 : u₀ = 0) : F.X.center + F.X.ins 0 u₀ ∈ F.X.O := h0 ▸ (γ.u_zero (le_refl (0 : ℝ))) ▸ γ.center_add_mem 0

include e in
/-- **It is enough to have the inputs at the own germ of compatible charts.** `F` is a system of compatible charts at `x`, `𝔤'` its germ seen from `u₀ = 0`, and `𝔤` any germ over `x`; the parts of both are the floors. `f_v`, `f_u` belong to `𝔤`, and `f_v'`, `f_u'` to `𝔤'`, for the same isomorphism `Φ` of the joined building. If the inputs `BlockInputs` hold for `𝔤'`, with the functional `-r` of the charts (`FaceSetup.outAt`) and all operators in `Lin(∂̄_J̃, x)`, `Lin(∂̄_J̃, x_b')` which are related along `𝔤'`, then `GermInputsAt` holds for `𝔤`. -/
theorem FaceSetup.germInputsAt_of_own (γ : F.X.OpenPath U) (hΛ : F.CylInj Λ) (hV : F.VanishCond Λ) (hc : F.CylHol) (hbump : R.S.A.X.PObj.AdmitsBumpFunctions) (h0 : u₀ = 0) (h1 : F.B.top = 1) (hg : IsFloorGerm hv hu M T Tb 𝔤.toVarGerm bv bu) (hg' : IsFloorGerm hv hu M T' Tb' 𝔤'.toVarGerm bv' bu') (honto' : 𝔤'.Onto)
    {Φ : Building.Iso (join le_rfl (δ.δ 0).pos (δ.δ 0).lt hv hu M) (T'.bld (R.S.A.X.PObj.levelVal 1 x))}
    {fv : Building.Iso v ((Tb bv).bld (R.S.A.X.PObj.levelVal 1 (xb bv)))} {fu : Building.Iso u ((Tb bu).bld (R.S.A.X.PObj.levelVal 1 (xb bu)))} {fv' : Building.Iso v ((Tb' bv').bld (R.S.A.X.PObj.levelVal 1 (xb' bv')))} {fu' : Building.Iso u ((Tb' bu').bld (R.S.A.X.PObj.levelVal 1 (xb' bu')))}
    (iv : IsFloorIso T (Tb bv) _ _ 0 (VarGermRel 𝔤.toVarGerm bv) (inLow (Φ.trans (trivIso T' T))) fv) (iu : IsFloorIso T (Tb bu) _ _ 1 (VarGermRel 𝔤.toVarGerm bu) (inUpp (Φ.trans (trivIso T' T))) fu)
    (iv' : IsFloorIso T' (Tb' bv') _ _ 0 (VarGermRel 𝔤'.toVarGerm bv') (inLow Φ) fv') (iu' : IsFloorIso T' (Tb' bu') _ _ 1 (VarGermRel 𝔤'.toVarGerm bu') (inUpp Φ) fu')
    (hO : F.X.center + F.X.ins 0 u₀ ∈ F.X.O)
    (own : ∀ (S' : ↥(𝔤'.point hys).T →L[ℝ] ↥(𝔤'.point hys).K) (hS' : S' ∈ (𝔤'.point hys).linSet R.F) (Sb' : ∀ b, ↥(𝔤'.pointb hyb' b).T →L[ℝ] ↥(𝔤'.pointb hyb' b).K) (hSb' : ∀ b, Sb' b ∈ (𝔤'.pointb hyb' b).linSet R.F),
      (𝔤'.blockData hys hyb' honto' (F.outAt G Λ e hys) (F.outAt_eq_zero_iff G Λ e hys hO h1) (F.dgb_eq_zero G Λ e hys hyb')).Related S' (ContinuousLinearMap.piMap Sb') →
        BlockInputs (XX := fun b => ↥(𝔤'.pointb hyb' b).T) (WW := fun b => ↥(𝔤'.pointb hyb' b).K) (𝔤'.blockData hys hyb' honto' (F.outAt G Λ e hys) (F.outAt_eq_zero_iff G Λ e hys hO h1) (F.dgb_eq_zero G Λ e hys hyb')) bu' bv' (ptOpr hF.2 (𝔤'.point hys) hS') (ptOpr hF.2 (𝔤'.pointb hyb' bu') (hSb' bu')) (ptOpr hF.2 (𝔤'.pointb hyb' bv') (hSb' bv'))
          (readOr hF.2 hys (decoOrx hd hX hF hft hsec hn hb T₀ T₀.mem hys e₁) hS') (readOr hF.2 (hyb' bu') (limDeco hd hX hF hft hsec hn hb (xb' bu') (Tb' bu') (d'.map fu') (hyb' bu')) (hSb' bu')) (readOr hF.2 (hyb' bv') (limDeco hd hX hF hft hsec hn hb (xb' bv') (Tb' bv') (d.map fv') (hyb' bv')) (hSb' bv')) (faceSign M d d' 𝔉.orbPar)) :
    GermInputsAt hd hX hF hft hsec hn hb M d d' T₀ e₁ Tb 𝔤 bv bu hys hyb fv fu := by
  intro honto ρ hρ k0 h hB hcv hin S hS Sb hSb hrel
  refine Nonempty.elim (FaceSetup.nonempty_germChange G Λ e hys hyb hyb' γ h0 h1 hg hg' hρ hin) fun Δ => ?_
  have K := exists_related_own G Λ e Δ γ hΛ hV hc hd hbump hF hsec h0 hg hg'.ne hg'.all (honto := honto) (honto' := honto') (hρ := hρ) (hρ' := F.outAt_eq_zero_iff G Λ e hys hO h1) (k0 := k0) (k0' := F.dgb_eq_zero G Λ e hys hyb') hS hSb hrel
  refine Exists.elim K fun S' K => Exists.elim K fun Sb' K => ?_
  exact Δ.blockInputs_limDeco hg'.all iv iu iv' iu' (decoOrx hd hX hF hft hsec hn hb T₀ T₀.mem hys e₁) hS hSb K.1 K.2.1 K.2.2.1 K.2.2.2.1 K.2.2.2.2.1 (own S' K.1 Sb' K.2.1 K.2.2.2.2.2)

end Own

end SFT

/-! The statements are long. They are left out of the count of the symbols for the library suggestions, which is made when the module is written; this has no effect on the statements and the proofs. -/
run_cmd
  for n in ["blockInputs", "conjOr_limDeco", "blockInputs_limDeco", "germInputsAt_of_own"] do
    Lean.modifyEnv fun env => Lean.LibrarySuggestions.nameDenyListExt.addEntry env n
