import GWMemoir.P1Zf13
import GWMemoir.P1Inp1
import GWMemoir.P1Fin11

/-!
# Two families of small size have the same space near the solutions

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 1.7, 3.13, for
the polyfolds `Z_F` of the covering families `F : P1FinFam`.

* `p1zfEval`: the evaluation maps `[α] ↦ (u(z_1), u(z_2), u(z_3))` on the space of all isomorphism
  classes; `p1zfEval_incl`: on `|Z_X|` they are the evaluation maps of `Z_X`;
  **`p1zfU_evaluation`**: they are sc-smooth on the polyfold `Z_{X,Y}`;
* **`p1zf_common`**: the identity on the common isomorphism classes is a homeomorphism between open
  subsets of `|Z_X|` and `|Z_Y|` which contain all solutions;
* **`p1zf_independence`**: the comparison of any two families `F`, `F'` of small size;
* **`p1zf_models`**: the same for any two models of `W → Z` below one size, and there are such
  models, with the natural orientation of `∂̄_J`.

The bundle `W`, the section `∂̄_J` and the orientation are not compared here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. The evaluation maps -/

/-- **The evaluation maps are sc-smooth on every chart.** -/
theorem p1zf_ev_chart {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (i : P1GIdx nN nT nC) :
    (p1g2Psi D i).P.IsScSmoothMap (powMPolyfold E2 S2 3)
      fun o => ULift.up.{1} fun k => (p1zfo D i o).u ((p1zfo D i o).dom.marked k) := by
  cases i with
  | sm => exact p1SmUnif_ev_isScSmoothMap D.hAs D.δs D.h0s D.hmonos D.rSm_pos D.rSm_le D.d
  | C s j =>
    exact p1CornerUnif_ev_isScSmoothMap D.CC D.hC1 D.hL isCutoff_stdCutoff (D.hRC s j)
      (D.hDC s j) (p1cdTau s)
  | N s j =>
    refine (p1nst_ev_isScSmooth D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
      isCutoff_stdCutoff s (D.cN s j) (D.hRN s j).pos).congr fun z _ => ?_
    exact congrArg ULift.up (funext fun k => (p1nfObj_ev s (D.hRN s j) z.down k).symm)
  | T j =>
    refine (p1tst_ev_isScSmooth D.CT D.hle isCutoff_stdCutoff (D.hΛo j) (D.hΛT j) (D.hκT j)
      (D.cT j) (D.hRT j).pos (D.hρT j)).congr fun z _ => ?_
    refine congrArg ULift.up (funext fun k => ?_)
    exact (p1tst_obj_ev (l := D.lT j) (κ := D.κT j + z.down.1.1.1) (c := D.cT j)
      (p1tuLam (D.hΛT j) (p1t1In z.down)) (D.hRT j)
      (p1toPt D.CT D.hle isCutoff_stdCutoff (p1tuPt (p1t1In z.down))
        (p1tuPt_lt (p1t1In z.down))) k).symm

/-- **The evaluation maps on the space of all isomorphism classes.** -/
def p1zfEval (ρ : P1zfRho) : P1zfM ρ → ULift.{1} (Fin 3 → S2) :=
  Quotient.lift (fun α : P1zfMap => ULift.up fun k => α.1.u (α.1.dom.marked k)) (by
    rintro α β ⟨f⟩
    refine congrArg ULift.up (funext fun k => ?_)
    have h := f.comm (α.1.dom.marked k)
    rw [f.φ.marked k] at h
    exact h.symm)

section Pair

variable {ρ : P1zfRho} {X Y : P1zfPack} (hX : P1zfAdm ρ X.E) (hY : P1zfAdm ρ Y.E)

/-- **On `|Z_X|` the evaluation maps are those of the family.** -/
theorem p1zfEval_incl (z : (p1g2Cat X.E).OrbitSpace) :
    p1zfEval ρ (p1zfIncl hX z) = evOrbit (p1gbLabel X.E) z := by
  obtain ⟨α, rfl⟩ := (p1g2Cat X.E).toGroupoidStr.surjective_π z
  rfl

/-- **The evaluation maps are sc-smooth on the polyfold `Z_{X,Y}`.** -/
theorem p1zfU_evaluation :
    Evaluation_ScSmooth E2 S2 (p1zfU_hB X Y) (p1zfU_theorem_3_13 hX hY) t4g_csClosed
      t4g_pointFinite (p1zfU_theorem_3_22 hX hY _)
      (t4g_theorem_1_6_sc (p1zfU_hsurj X Y) (p1zfU_hSC X Y) _)
      (subLabel (⋃ i, p1zfUOb X Y i) (t4gOb_finite _ (p1zfU_haut X Y))) := by
  rintro ⟨⟨Ψ, hΨ⟩, α, i, e, -⟩
  change Ψ = _ at e
  subst e
  rcases i with i | i
  · exact p1zf_ev_chart X.E i
  · exact p1zf_ev_chart Y.E i

/-! ## 2. The common part -/

/-- `|Z_X|` is not empty. -/
instance p1zf_nonempty (X : P1zfPack) : Nonempty (p1g2Cat X.E).OrbitSpace :=
  ⟨(p1g2Cat X.E).π ((p1g2Psi X.E .sm).obj
    (p1Mz X.E.hAs X.E.δs X.E.h0s X.E.hmonos X.E.rSm_pos p1Std))⟩

/-- **The identity on the common isomorphism classes** is a homeomorphism `e` between open subsets
of `|Z_X|` and `|Z_Y|`: `e` is defined exactly at the classes of `Z_X` which are classes of `Z_Y`,
and `e[α] = [α]`.  Both subsets contain all solutions. -/
theorem p1zf_common (TX : (p1g2UC X.E).TransitionData) (TY : (p1g2UC Y.E).TransitionData)
    (sX : P1zfAll X.E) (sY : P1zfAll Y.E) :
    ∃ e : @OpenPartialHomeomorph (p1g2Cat X.E).OrbitSpace (p1g2Cat Y.E).OrbitSpace
        ((basicOf _ TX).natTop (p1g2_hasClassUniformizers X.E))
        ((basicOf _ TY).natTop (p1g2_hasClassUniformizers Y.E)),
      e.source = p1zfIncl hX ⁻¹' range (p1zfIncl hY) ∧
      e.target = p1zfIncl hY ⁻¹' range (p1zfIncl hX) ∧
      (∀ z ∈ e.source, p1zfIncl hY (e z) = p1zfIncl hX z) ∧
      p1zfSol ρ ⊆ p1zfIncl hX '' e.source ∧ p1zfSol ρ ⊆ p1zfIncl hY '' e.target := by
  let _ := (basicOf _ TX).natTop (p1g2_hasClassUniformizers X.E)
  let _ := (basicOf _ TY).natTop (p1g2_hasClassUniformizers Y.E)
  have eX := p1zf_isOpenEmbedding_incl hX TX
  have eY := p1zf_isOpenEmbedding_incl hY TY
  let e := (eX.toOpenPartialHomeomorph (p1zfIncl hX)).trans
    (eY.toOpenPartialHomeomorph (p1zfIncl hY)).symm
  have hs : e.source = p1zfIncl hX ⁻¹' range (p1zfIncl hY) := by
    simp [e]
  have ht : e.target = p1zfIncl hY ⁻¹' range (p1zfIncl hX) := by
    simp [e]
  refine ⟨e, hs, ht, fun z hz => ?_, ?_, ?_⟩
  · rw [hs] at hz
    exact (eY.toOpenPartialHomeomorph (p1zfIncl hY)).right_inv (by simpa using hz)
  · rintro x hx
    obtain ⟨z, rfl⟩ := p1zf_sol_mem hX sX hx
    exact ⟨z, by rw [hs]; exact p1zf_sol_mem hY sY hx, rfl⟩
  · rintro x hx
    obtain ⟨z, rfl⟩ := p1zf_sol_mem hY sY hx
    exact ⟨z, by rw [ht]; exact p1zf_sol_mem hX sX hx, rfl⟩

/-- **The comparison of two families `X`, `Y`**: a polyfold `Z_{X,Y}` which contains `Z_X` and
`Z_Y` as open subsets, both containing all solutions, and the charts of `X` and `Y` are locally
sc-diffeomorphic over the common isomorphism classes. -/
structure P1zfCompare : Prop where
  /-- Near every pair of points with isomorphic objects the objects correspond under an
  sc-diffeomorphism between open sets. -/
  charts : ∀ i i', P1zfLoc (p1g2Psi X.E i).P (p1zfo X.E i) (p1g2Psi Y.E i').P (p1zfo Y.E i')
  /-- Theorem 3.22 for `Z_{X,Y}`. -/
  proper : Theorem_3_22 (p1zfUUC X Y) (p1zfUTD hX hY)
  /-- `Z_{X,Y}` is a metrizable space. -/
  metrizable : @MetrizableSpace _ (p1zfUTop hX hY)
  /-- `|Z_X|` is open in `|Z_{X,Y}|`, with the induced topology. -/
  left : ∀ T : (p1g2UC X.E).TransitionData, @Topology.IsOpenEmbedding _ _
    ((basicOf _ T).natTop (p1g2_hasClassUniformizers X.E)) (p1zfUTop hX hY) (p1zfUL X Y)
  /-- `|Z_Y|` is open in `|Z_{X,Y}|`, with the induced topology. -/
  right : ∀ T : (p1g2UC Y.E).TransitionData, @Topology.IsOpenEmbedding _ _
    ((basicOf _ T).natTop (p1g2_hasClassUniformizers Y.E)) (p1zfUTop hX hY) (p1zfUR X Y)
  /-- The common part is open in the space of all isomorphism classes. -/
  isOpen : IsOpen (range (p1zfIncl hX) ∩ range (p1zfIncl hY))
  /-- The common part contains all solutions. -/
  sol : p1zfSol ρ ⊆ range (p1zfIncl hX) ∩ range (p1zfIncl hY)

theorem p1zf_compare (sX : P1zfAll X.E) (sY : P1zfAll Y.E) : P1zfCompare hX hY where
  charts := p1zf_cross hX.ok hY.ok hX.charts hY.charts
  proper := p1zfU_theorem_3_22 hX hY _
  metrizable := p1zfU_metrizable hX hY
  left := p1zfUL_isOpenEmbedding hX hY
  right := p1zfUR_isOpenEmbedding hX hY
  isOpen := p1zf_isOpen_common hX hY
  sol := (p1zf_common_nhd hX hY sX sY).2.2

end Pair

/-! ## 3. Families and models -/

/-- **Independence of the family near the solutions.**  There is a size `σ` such that any two
covering families `F`, `F'` which fit `σ` are comparable: with `X`, `Y` the families `F.D`, `F'.D`
(the chosen tree charts are put in, `p1zfOf_E`), `P1zfCompare` holds. -/
theorem p1zf_independence : ∃ σ : P1faSize, ∀ (F F' : P1FinFam) (hF : P1faFit σ F)
    (hF' : P1faFit σ F'), (p1zfOf F hF).E = F.D ∧ (p1zfOf F' hF').E = F'.D ∧
      ∃ (hX : P1zfAdm p1zfRho (p1zfOf F hF).E) (hY : P1zfAdm p1zfRho (p1zfOf F' hF').E),
        P1zfCompare hX hY := by
  obtain ⟨σ, h⟩ := p1zf_small_adm p1zf_sys
  exact ⟨σ, fun F F' hF hF' => ⟨p1zfOf_E F hF, p1zfOf_E F' hF', (h F hF).1, (h F' hF').1,
    p1zf_compare _ _ (h F hF).2 (h F' hF').2⟩⟩

/-- **Two models of `W → Z` below one size have the same space near the solutions**, and below this
size there are models with the natural orientation of `∂̄_J`. -/
theorem p1zf_models : ∃ σ : P1faSize, (∃ M : P1fbModel, P1faFit σ M.F ∧ M.Oriented) ∧
    ∀ (M M' : P1fbModel) (hF : P1faFit σ M.F) (hF' : P1faFit σ M'.F),
      (p1zfOf M.F hF).E = M.F.D ∧ (p1zfOf M'.F hF').E = M'.F.D ∧
      ∃ (hX : P1zfAdm p1zfRho (p1zfOf M.F hF).E) (hY : P1zfAdm p1zfRho (p1zfOf M'.F hF').E),
        P1zfCompare hX hY := by
  obtain ⟨σ, h⟩ := p1zf_independence
  exact ⟨σ, p1fd_exists_model σ, fun M M' hF hF' => h M.F M'.F hF hF'⟩

/-- **The point set of every `Z_F` of small size in the space of all isomorphism classes**: there
is an open embedding `ι`, `ι[α] = [α]`, of `|Z_F|` with its natural topology, and its range
contains all solutions. -/
theorem p1zf_family_open : P1faSmall fun F => ∀ T : (p1g2UC F.D).TransitionData,
    ∃ ι : (p1g2Cat F.D).OrbitSpace → P1zfM p1zfRho,
      @Topology.IsOpenEmbedding _ _ ((basicOf _ T).natTop (p1g2_hasClassUniformizers F.D)) _ ι ∧
      (∀ α : (p1g2Cat F.D).Obj, ∃ a : P1zfMap, HEq a.1 α.1 ∧
        ι ((p1g2Cat F.D).π α) = p1zfCl p1zfRho a) ∧ p1zfSol p1zfRho ⊆ range ι := by
  obtain ⟨σ, h⟩ := p1zf_small_adm p1zf_sys
  refine ⟨σ, fun F hF => ?_⟩
  have key : ∀ D : P1GData2 F.nN F.nT F.nC, (p1zfOf F hF).E = D →
      ∀ T : (p1g2UC D).TransitionData, ∃ ι : (p1g2Cat D).OrbitSpace → P1zfM p1zfRho,
      @Topology.IsOpenEmbedding _ _ ((basicOf _ T).natTop (p1g2_hasClassUniformizers D)) _ ι ∧
      (∀ α : (p1g2Cat D).Obj, ∃ a : P1zfMap, HEq a.1 α.1 ∧
        ι ((p1g2Cat D).π α) = p1zfCl p1zfRho a) ∧ p1zfSol p1zfRho ⊆ range ι := by
    rintro _ rfl T
    exact ⟨p1zfIncl (h F hF).1, p1zf_isOpenEmbedding_incl _ T,
      fun α => ⟨⟨α.1, p1zf_ob_cls (h F hF).1 α⟩, HEq.rfl, rfl⟩, p1zf_sol_mem _ (h F hF).2⟩
  exact key F.D (p1zfOf_E F hF)

end GWMemoir
