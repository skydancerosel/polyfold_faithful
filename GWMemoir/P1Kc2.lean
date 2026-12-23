import GWMemoir.P1Kc1
import GWMemoir.P1Hl9
import GWMemoir.P1Hx1
import GWMemoir.P1Hx2
import GWMemoir.P1Hp9

/-!
# The polyfold structure on the space of all stable maps of the class `[ℙ¹]`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.26, Theorems 3.13
and 3.22, Theorem 1.6 and Theorem 1.8, for genus `0`, three marked points and `Q = ℙ¹ = S²`: the
category `p1hmZCat` of all stable maps of the class, with the charts `p1hiFam B Q` of
`GWMemoir.P1Hi16`.

* `p1kc_kind`, **`p1kc_closed`**: the closure condition with one neighbourhood for all charts;
* **`p1kc_structure`**: Theorem 3.13, a topology which is metrizable, second countable and
  paracompact and for which the charts are open embeddings, Theorem 3.22 and the polyfold structure
  for all transition data, and a locally finite shrinking;
  **`p1kcZ_structure`**: the same for the family with the conditions `p1kcExt B`, for every `B`;
  **`p1kcZ0_structure`**, **`p1kcZ0_polyfold`**: for the charts `p1hiBase0`, with no hypothesis;
* `p1kcTop B Q`, **`p1kcTop_eq`**: the topology does not depend on the further conditions `Q`;
  **`p1kc_id_chart`**: the identity of `Z` is an sc-diffeomorphism in the charts of the families
  for `Q` and `Q'`;
* **`p1kc_thin`**, `p1kc_thin_bd`: in every chart the points with a nodal domain are thin;
  **`p1kc_thin_Z`**: so are the classes of the maps with a nodal domain in `Z`;
  `p1kc_cov_sm`: the other classes are met by the charts at smooth centres; **`p1kc_or`**: the
  condition on a bundle chart for the natural orientation (`P1hpOr`);
* **`p1kc_ev`**: the evaluation at the marked points is sc-smooth on every chart; `p1kcEv`,
  **`p1kcEv_continuous`**: it is continuous on `Z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff stdCutoff isCutoff_stdCutoff)
open GroupoidalCategory.BasicConstruction

/-! ## 1. The closure condition and the structure -/

section Str

variable {B : P1hiBase} {Q Q' : P1hiExt B}

/-- **The charts of the family are of the four types** of the closure theorem. -/
theorem p1kc_kind : ∀ i : P1hiIdx B Q,
    P1hlKind p1zfd fun q : (p1hiFam i).O => ((p1hiFam i).obj q).1
  | .sm u _ hR => p1hl_kind_smooth (p1hiCen u) p1mob8CT.hδ0 hR p1zfd
  | .N _ h _ _ => p1hl_kind_N _ _ _ _ _ (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0
      isCutoff_stdCutoff h B.N_h1
  | .T _ h _ _ => p1hl_kind_T B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h
  | .C _ h _ _ _ => p1hl_kind_C B.CC isCutoff_stdCutoff h B.C_h1 B.C_hL

/-- **The closure condition with one neighbourhood for all charts** (memoir Theorem 3.22). -/
theorem p1kc_closed (hQ : P1kcNk Q) : P1hmClosed (p1hiFam (B := B) (Q := Q)) :=
  p1hl_closed_kinds (p1kc_loc hQ) p1kc_kind

/-- **The structure on the space `Z` of all stable maps** of genus `0` with three marked points and
class `[ℙ¹]`, from the charts of the family. -/
theorem p1kc_structure (hQ : P1kcNk Q) :
    Theorem_3_13 (p1hmUC (p1hiFam (B := B) (Q := Q))) (p1hmCS _) ∧
    (∀ i : P1hiIdx B Q, @Topology.IsOpenEmbedding _ _ _ (p1hmTop (p1hiFam (B := B) (Q := Q)))
      (p1hmπ p1hiFam i)) ∧
    @T3Space _ (p1hmTop (p1hiFam (B := B) (Q := Q))) ∧
    @SecondCountableTopology _ (p1hmTop (p1hiFam (B := B) (Q := Q))) ∧
    @MetrizableSpace _ (p1hmTop (p1hiFam (B := B) (Q := Q))) ∧
    @ParacompactSpace _ (p1hmTop (p1hiFam (B := B) (Q := Q))) ∧
    Nonempty (p1hmUC (p1hiFam (B := B) (Q := Q))).TransitionData ∧
    (∀ T : (p1hmUC (p1hiFam (B := B) (Q := Q))).TransitionData,
      (basicOf _ T).natTop (p1hmHB (p1hi_cov B Q)) =
        p1hmTop (p1hiFam (B := B) (Q := Q)) ∧
      Theorem_3_22 (p1hmUC (p1hiFam (B := B) (Q := Q))) T ∧
      ∃ hm : @MetrizableSpace p1hmZCat.OrbitSpace ((basicOf _ T).natTop (p1hmHB (p1hi_cov B Q))),
      (basicOf _ T).IsZhou ∧ (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ T).toGCTOfMetrizable (p1hmHB (p1hi_cov B Q))
        hm).toGroupoidStr.OrbitSpace)) ∧
    Nonempty (P1hmShr (p1hiFam (B := B) (Q := Q))) :=
  p1hmZ_structure (p1hi_hG B Q) (p1hi_hSC B Q) (p1hi_hct B Q) (p1kc_loc hQ) (p1kc_closed hQ)

/-- **All conditions on the family together**: trivial groups, second countable domains, countably
many charts cover, local transitions, closure. -/
theorem p1kc_all (hQ : P1kcNk Q) : (∀ i : P1hiIdx B Q, Subsingleton (p1hiFam i).G) ∧
    (∀ i : P1hiIdx B Q, SecondCountableTopology (p1hiFam i).O) ∧
    P1hmCount (p1hiFam (B := B) (Q := Q)) ∧ P1hmLoc (p1hiFam (B := B) (Q := Q)) ∧
    P1hmClosed (p1hiFam (B := B) (Q := Q)) :=
  ⟨p1hi_hG B Q, p1hi_hSC B Q, p1hi_hct B Q, p1kc_loc hQ, p1kc_closed hQ⟩

/-! ## 2. The topology -/

variable (B Q) in
/-- **The topology of the space `Z` of all stable maps** (memoir Definition 3.26), from the family
with the further conditions `Q`. -/
@[instance_reducible] def p1kcTop : TopologicalSpace p1hmZCat.OrbitSpace :=
  p1hmTop (p1hiFam (B := B) (Q := Q))

/-- **The topology does not depend on the further conditions.** -/
theorem p1kcTop_eq (hQ : P1kcNk Q) (hQ' : P1kcNk Q') : p1kcTop B Q = p1kcTop B Q' :=
  p1hmTop_eq (p1hi_cov B Q) (p1hi_cov B Q') (p1kc_loc₂ hQ hQ') (p1kc_loc₂ hQ' hQ)

/-- **The identity of `Z` in the charts of two families** with different further conditions is
given by sc-diffeomorphisms between open sets. -/
theorem p1kc_id_chart (hQ : P1kcNk Q) (hQ' : P1kcNk Q') (i : P1hiIdx B Q) (j : P1hiIdx B Q')
    (q : (p1hiFam i).O) (q' : (p1hiFam j).O) (h : p1hmπ p1hiFam i q = p1hmπ p1hiFam j q') :
    ∃ (V : Set (p1hiFam i).O) (τ : (p1hiFam i).O → (p1hiFam j).O)
      (g : (p1hiFam j).O → (p1hiFam i).O), IsOpen V ∧ q ∈ V ∧ τ q = q' ∧
      (p1hiFam i).P.IsScDiffeoOn (p1hiFam j).P τ g V (τ '' V) ∧
      ∀ x ∈ V, p1hmπ p1hiFam i x = p1hmπ p1hiFam j (τ x) := by
  obtain ⟨V, τ, g, hV, hq, h1, h2, h3⟩ := p1kc_locT₂ hQ hQ' i j q q' (p1hm_π_iff.1 h)
  exact ⟨V, τ, g, hV, hq, h1, h3, fun x hx => p1hm_π_iff.2 (h2 x hx)⟩

end Str

/-- **The structure on `Z` for every choice of the tree charts**, with the conditions `p1kcExt B`
on the radii and no hypothesis. -/
theorem p1kcZ_structure (B : P1hiBase) :
    P1hmClosed (p1hiFam (B := B) (Q := p1kcExt B)) ∧
    Theorem_3_13 (p1hmUC (p1hiFam (B := B) (Q := p1kcExt B))) (p1hmCS _) ∧
    @T3Space _ (p1kcTop B (p1kcExt B)) ∧ @MetrizableSpace _ (p1kcTop B (p1kcExt B)) ∧
    ∀ T, Theorem_3_22 (p1hmUC (p1hiFam (B := B) (Q := p1kcExt B))) T :=
  p1hlZ_structure (p1hi_hG B _) (p1hi_hSC B _) (p1hi_hct B _) (p1kc_loc p1kcNk_ext) p1kc_kind

/-- The further conditions used for the charts `p1hiBase0`: the bound at the second node of the
chain, and no other. -/
abbrev p1kcExt0 : P1hiExt p1hiBase0 := (p1kcExt p1hiBase0).and (p1hiExt0 p1hiBase0)

lemma p1kcNk0 : P1kcNk p1kcExt0 := p1kcNk_ext.and_left

/-- **The structure on the space `Z` of all stable maps**, for the tree charts `p1hiBase0`, with no
hypothesis. -/
theorem p1kcZ0_structure :
    P1hmClosed (p1hiFam (B := p1hiBase0) (Q := p1kcExt0)) ∧
    Theorem_3_13 (p1hmUC (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))) (p1hmCS _) ∧
    (∀ i : P1hiIdx p1hiBase0 p1kcExt0,
      @Topology.IsOpenEmbedding _ _ _ (p1kcTop p1hiBase0 p1kcExt0) (p1hmπ p1hiFam i)) ∧
    @T3Space _ (p1kcTop p1hiBase0 p1kcExt0) ∧
    @SecondCountableTopology _ (p1kcTop p1hiBase0 p1kcExt0) ∧
    @MetrizableSpace _ (p1kcTop p1hiBase0 p1kcExt0) ∧
    @ParacompactSpace _ (p1kcTop p1hiBase0 p1kcExt0) ∧
    Nonempty (p1hmUC (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))).TransitionData ∧
    (∀ T, Theorem_3_22 (p1hmUC (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))) T) ∧
    Nonempty (P1hmShr (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := p1kc_structure p1kcNk0
  exact ⟨p1kc_closed p1kcNk0, h1, h2, h3, h4, h5, h6, h7, fun T => (h8 T).2.1, h9⟩

/-- **The polyfold structure on the space `Z` of all stable maps**, for the tree charts `p1hiBase0`
and all transition data, with no hypothesis: the natural topology is `p1kcTop`, it is metrizable,
and the orbit space of the resulting category has a polyfold structure. -/
theorem p1kcZ0_polyfold (T : (p1hmUC (p1hiFam (B := p1hiBase0) (Q := p1kcExt0))).TransitionData) :
    (basicOf _ T).natTop (p1hmHB (p1hi_cov _ _)) = p1kcTop p1hiBase0 p1kcExt0 ∧
    ∃ hm : @MetrizableSpace p1hmZCat.OrbitSpace ((basicOf _ T).natTop (p1hmHB (p1hi_cov _ _))),
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ T).toGCTOfMetrizable (p1hmHB (p1hi_cov _ _))
        hm).toGroupoidStr.OrbitSpace) := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := p1kc_structure p1kcNk0
  obtain ⟨h1, -, hm, -, h2, h3, h4⟩ := h T
  exact ⟨h1, hm, h2, h3, h4⟩

/-! ## 3. The maps with a nodal domain -/

section Thin

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **In every chart of the family the points with a nodal domain are thin.** -/
theorem p1kc_thin : ∀ i : P1hiIdx B Q,
    P1ohThin (p1hxGl fun q : (p1hiFam i).O => ((p1hiFam i).obj q).1)
  | .sm u _ hR => (p1hpOr_smooth (d := p1zfd) (p1hiCen u) p1mob8CT.hδ0 hR).thin
  | .N _ h _ _ => p1hx_thin_hf _ _ _ _ _ (p1nb_glueCharts B.CN) (p1nb_sigDisc B.CN) B.CN.hδ0
      isCutoff_stdCutoff h
  | .T _ h _ _ => p1hx_thin_hg B.CT B.T_hle B.T_hE isCutoff_stdCutoff h
  | .C _ h _ _ _ => p1hx_thin_hh B.CC isCutoff_stdCutoff h

/-- **Thinness for all bundle data over the charts**: the first condition for the natural
orientation. -/
theorem p1kc_thin_bd (i : P1hiIdx B Q) (A : P1hmBd (p1hiFam i)) : P1ohThin (p1hpGl A.toB) :=
  p1hx_thin_bd (p1kc_thin i) A

/-- **The classes of the maps with a nodal domain are thin in `Z`.** -/
theorem p1kc_thin_Z (hQ : P1kcNk Q) :
    @P1ohThin _ (p1kcTop B Q) (p1hmZCat.π '' {α | Nonempty (α.1.dom.Iso sphere3)}) := by
  let _ := p1kcTop B Q
  have hem := (p1kc_structure hQ).2.1
  set R := p1hmZCat.π '' {α : p1hmZCat.Obj | Nonempty (α.1.dom.Iso sphere3)}
  have hR : ∀ i : P1hiIdx B Q, p1hmπ p1hiFam i ⁻¹' R =
      p1hxGl fun q : (p1hiFam i).O => ((p1hiFam i).obj q).1 := fun i => by
    ext q
    refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨α, ⟨φ⟩, h⟩
    obtain ⟨f⟩ := p1hm_π_iff.1 h
    exact ⟨f.symm.φ.trans φ⟩
  refine ⟨(p1hm_isOpen_iff (Φ := p1hiFam (B := B) (Q := Q))).2 fun i => ?_, fun z W hW hz => ?_⟩
  · rw [hR]; exact (p1kc_thin i).isOpen
  · obtain ⟨i, q, rfl⟩ := (p1hi_cov B Q).surj z
    obtain ⟨V, hV, hq, hVW, hc⟩ := (p1kc_thin i).conn q _ (hW.preimage (hem i).continuous) hz
    refine ⟨p1hmπ p1hiFam i '' V, (hem i).isOpenMap V hV, mem_image_of_mem _ hq,
      image_subset_iff.2 hVW, ?_⟩
    rw [← image_inter_preimage, hR]
    exact hc.image _ (hem i).continuous.continuousOn

/-- **Every object of a chart with a smooth domain is isomorphic to an object of a smooth chart** of
the family. -/
theorem p1kc_cov_sm (α : p1hmZCat.Obj) (h : Nonempty (α.1.dom.Iso sphere3)) :
    ∃ (u : P1hsSm) (R : ℝ) (hR : 0 < R) (y : (p1hiFam (.sm u R hR : P1hiIdx B Q)).O),
      Nonempty (α.1.Iso ((p1hiFam (.sm u R hR : P1hiIdx B Q)).obj y).1) := by
  obtain ⟨u, hu⟩ := p1hs_countable
  obtain ⟨hg, hc⟩ := p1hmZ_mem.1 α.2
  obtain ⟨φ⟩ := h
  obtain ⟨n, m, z, hz⟩ := hu p1zfd α.1 hg (p1hp_nodes_of_iso φ) hc p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono
  exact ⟨u n, m + 1, Nat.cast_add_one_pos m, z, hz⟩

/-- **The condition on a bundle chart for the natural orientation**: it holds for all bundle data
over a chart of the family which are comparable, with forms, with the bundles over the smooth
charts. -/
theorem p1kc_or (i : P1hiIdx B Q) (A : P1hmBd (p1hiFam i))
    (hl : ∀ (u : P1hsSm) (R : ℝ) (hR : 0 < R), P1zbLoc A.toB (p1hsB (p1hiCen u) hR p1zfd)) :
    P1hpOr A.toB where
  thin := p1kc_thin_bd i A
  loc x hx _ := by
    obtain ⟨u, R, hR, y, hy⟩ := p1kc_cov_sm (B := B) (Q := Q) ((p1hiFam i).obj x) hx
    exact ⟨p1hiCen u, R, hR, y, p1mob8CT.hδ0, hl u R hR x y hy⟩

end Thin

/-! ## 4. The evaluation maps -/

section Ev

/-- `v ↦ ex(q, v)` is `C^∞` for the projection onto the sphere. -/
theorem p1kc_contMDiff_ex (q : S2) :
    ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ fun v : E2 => ncM_localAddition.ex ⟨q, v⟩ := fun v => by
  have h : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E3) ∞ fun v : E2 => (q : E3) + incD q v :=
    (contDiff_const.add (incD q).contDiff).contMDiff
  exact ContMDiffAt.comp (g := retr) (f := fun v : E2 => (q : E3) + incD q v) v
    (ncM_contMDiffAt_retr (ncM_lift_ne_zero q v)) (h v)

/-- `w ↦ (ex(u(eᵢ), wᵢ))ᵢ`. -/
def p1kcSmG (u : S2 → S2) (w : Fin 3 → E2) : Fin 3 → S2 := fun i =>
  ncM_localAddition.ex ⟨u (pt i), w i⟩

theorem contMDiff_p1kcSmG (u : S2 → S2) :
    ContMDiff 𝓘(ℝ, Fin 3 → E2) (powModel E2 3) ∞ (p1kcSmG u) := by
  refine p1ev_contMDiff_pi fun i => ?_
  have hp : ContMDiff 𝓘(ℝ, Fin 3 → E2) 𝓘(ℝ, E2) ∞ fun w : Fin 3 → E2 => w i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => E2) i).contDiff.contMDiff
  exact (p1kc_contMDiff_ex _).comp hp

/-- **The evaluation at the marked points is sc-smooth on the charts at smooth centres.** -/
theorem p1kc_ev_smooth (K : P1hsCen) {R : ℝ} (hR : 0 < R) (d : ℝ) :
    (p1hsUnif K hR d).P.IsScSmoothMap (powMPolyfold E2 S2 3) fun z =>
      (ULift.up fun i => ((p1hsUnif K hR d).obj z).1.u
        (((p1hsUnif K hR d).obj z).1.dom.marked i) : ULift.{1} (Fin 3 → S2)) :=
  p1cev_retract_comp (p1ggc_isScRetract_ball K.C.W R) ⟨0, mem_ball_self hR⟩ Homeomorph.ulift
    (p1zfEv K.C) (G := fun w => ULift.up (p1kcSmG K.C.u w)) (contMDiff_p1kcSmG K.C.u)

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **The evaluation at the three marked points is sc-smooth on every chart of the family**
(memoir Theorem 1.8), in the form of `P1hmBd.Ok.ev`. -/
theorem p1kc_ev : ∀ i : P1hiIdx B Q, (p1hiFam i).P.IsScSmoothMap (powMPolyfold E2 S2 3)
    fun x => ULift.up (evObj (subLabel (⋃ i, p1hmZOb i) (t4gOb_finite p1hmZOb p1hmZ_haut))
      ((p1hiFam i).obj x))
  | .sm u _ hR => p1kc_ev_smooth (p1hiCen u) hR p1zfd
  | .N _ h _ _ => p1ht_ev h B.N_h1 (p1hi_sub_N B h)
  | .T _ h _ _ => p1hx_hg_ev B.CT B.T_hle B.T_hE B.T_h1 isCutoff_stdCutoff h
  | .C _ h _ _ _ => p1hx_hh_ev B.CC isCutoff_stdCutoff h B.C_h1 B.C_hL

/-- **The evaluation at the three marked points on `Z`.** -/
def p1kcEv : p1hmZCat.OrbitSpace → ULift.{1} (Fin 3 → S2) :=
  evOrbit (subLabel (⋃ i, p1hmZOb i) (t4gOb_finite p1hmZOb p1hmZ_haut))

/-- **The evaluation in the charts is sc-smooth.** -/
theorem p1kcEv_chart (i : P1hiIdx B Q) :
    (p1hiFam i).P.IsScSmoothMap (powMPolyfold E2 S2 3) (p1kcEv ∘ p1hmπ p1hiFam i) := p1kc_ev i

/-- **The evaluation is continuous on `Z`.** -/
theorem p1kcEv_continuous : @Continuous _ _ (p1kcTop B Q) _ p1kcEv := by
  let _ := p1kcTop B Q
  refine continuous_def.2 fun W hW =>
    (p1hm_isOpen_iff (Φ := p1hiFam (B := B) (Q := Q))).2 fun i => ?_
  have h := (p1kcEv_chart i).continuousOn
  exact hW.preimage (continuousOn_univ.1 h)

end Ev

end GWMemoir
