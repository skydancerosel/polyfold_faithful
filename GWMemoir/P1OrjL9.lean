import GWMemoir.P1OrjL8

/-!
# The local data of the evaluations at the smooth glued points of the nodal charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.11 and 1.12
(pp. 14–17), Theorem 4.6 (p. 101, the complex orientation), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`; the book,
§6.6, §2.6.

* `p1oll_glob`: the bundle of a chart in the model over all charts;
* **`p1oll_evLoc`**: `P1olEvLoc` from `P1ollIso` on the nodal charts and `P1olbMain`;
* **`p1oll_small_charts`**: on families of small size the nodal charts have local charts into the
  models at smooth centres at all glued points;
* **`p1oll_small_evIn`**: `P1faSmall P1olEvIn` from `P1olbMain`;
* **`p1oll_evIn`**, **`p1oll_ori`**: `P1faSmall P1olEvIn` and `P1faSmall P1fbOri`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open Polyfold.SBLocalization GWMemoir.Neck

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The model over all charts -/

section Model

variable {nN nT nC : ℕ} (D : P1GData2 nN nT nC) (In : P1G2TransIn D)
  (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)) (N : P1GBNodal D In h322)
  (hT : P1GBTrans D In h322 (p1gbAllB N) (p1gbAllG N)) (k' : ℕ) (δ' : ℝ)

local notation "C0" => p1gbAll_chartCR N
local notation "FB" => p1gbFb D In h322 hT
local notation "H39" => p1gb_proposition_3_39 D In h322 hT
local notation "IV" => p1gbFibRep D In h322 hT (C0) k' δ'
local notation "HD" => p1gbFibRep_dbarInDom D In h322 hT (C0) k' δ'
local notation "CV" => p1gbCover D In h322 hT
local notation "FF" => dbarFunctor (FB) (H39) (IV) (HD) (CV)
set_option quotPrecheck false in
local notation "MX" => p1ohMX D In h322 N hT

/-- The isomorphism `W_Ψ̄|_{O_i} ≅ K_i` on base points. -/
theorem p1oll7_ϕ (i : (CV).ι) (z : (p1gbΨ D In h322 i.down).O) :
    (p1ori7L D In h322 N hT i).ϕ (⟨i, z⟩ : (MX).Obj) = z :=
  StrongBundle.sigmaMkLocalIso_g_mk (fun i => ((CV).Ψ i).1.B) i (p1gbPt D i.down) z

/-- The isomorphism `W_Ψ̄|_{O_i} ≅ K_i` on vectors. -/
theorem p1oll7_Φ (i : (CV).ι) (k : (p1gbAllB N i.down).K) :
    (p1ori7L D In h322 N hT i).Φ (⟨i, k⟩ : (MX).W) = k :=
  StrongBundle.sigmaMkLocalIso_Ψ_mk (fun i => ((CV).Ψ i).1.B) i (p1gbPt D i.down) k

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- `F(i, z) = (i, g_i(z))`. -/
theorem p1oll_F_mk (i : (CV).ι) (z : (p1gbΨ D In h322 i.down).O) :
    (FF) (⟨i, z⟩ : (MX).Obj) =
      (⟨i, (p1gbAllB N i.down).lift z (p1gbAllG N i.down z)⟩ : (MX).W) := by
  rw [p1ori_F_eq D In h322 N hT k' δ']
  exact congrArg (fun w => (⟨i, w⟩ : (MX).W))
    (congrFun (p1ori_piece_eq D In h322 N hT k' δ' i) z)

variable (J : ∀ i (x : (p1gbΨ D In h322 i).O),
    (p1gbAllB N i).rep.L x →L[ℝ] (p1gbAllB N i).rep.L x)

/-- The structure `J_i(z)` on the fibre of `K_i → O_i` over `z`. -/
def p1ollJN (i : P1GIdx nN nT nC) (z : (p1gbΨ D In h322 i).O) (k : (p1gbAllB N i).p ⁻¹' {z}) :
    (p1gbAllB N i).p ⁻¹' {z} :=
  ((p1gbAllB N i).fiber z).symm (J i z ((p1gbAllB N i).fiber z k))

set_option quotPrecheck false in
local notation "JX" => p1ohJW (p1gb_hcov D In h322) hT.choose (p1gb_hG D In h322)
  (p1g2SZ D In h322) (p1gb_memS D In h322) hT.choose_spec.1 J

/-- The vectors of the model over `(i, z)`. -/
theorem p1oll_fib_mk (i : (CV).ι) (z : (p1gbΨ D In h322 i.down).O)
    (v : (MX).P ⁻¹' {(⟨i, z⟩ : (MX).Obj)}) :
    ∃ k : (p1gbAllB N i.down).p ⁻¹' {z}, v.1 = (⟨i, k.1⟩ : (MX).W) := by
  obtain ⟨⟨i', k⟩, hv⟩ := v
  change (⟨i', (p1gbAllB N i'.down).p k⟩ : Σ i : ULift.{1} (P1GIdx nN nT nC),
    (p1gbΨ D In h322 i.down).O) = ⟨i, z⟩ at hv
  obtain ⟨rfl, hk⟩ := Sigma.mk.inj_iff.1 hv
  exact ⟨⟨k, eq_of_heq hk⟩, rfl⟩

/-- The structure `J` on the fibre of the model over `(i, z)`. -/
theorem p1oll_JX_mk (i : (CV).ι) (z : (p1gbΨ D In h322 i.down).O)
    (k : (p1gbAllB N i.down).p ⁻¹' {z})
    (v : (MX).P ⁻¹' {(⟨i, z⟩ : (MX).Obj)}) (hv : v.1 = (⟨i, k.1⟩ : (MX).W)) :
    ((JX) ⟨i, z⟩ v).1 = (⟨i, (p1ollJN D In h322 N J i.down z k).1⟩ : (MX).W) := by
  obtain ⟨v, hv'⟩ := v
  change v = _ at hv
  subst hv
  rfl

/-- The structures on the fibres of one chart at equal base points. -/
theorem p1oll_JB_congr (i : P1GIdx nN nT nC) {z z' : (p1gbΨ D In h322 i).O} (e : z' = z)
    (k : (p1gbAllB N i).p ⁻¹' {z}) (k' : (p1gbAllB N i).p ⁻¹' {z'}) (h : k.1 = k'.1) :
    (p1ollJN D In h322 N J i z k).1 = (p1ollJN D In h322 N J i z' k').1 := by
  subst e
  obtain rfl : k = k' := Subtype.ext h
  rfl

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The section in the summand `O_i`. -/
theorem p1oll_glob_sec (i : (CV).ι) : ∀ a ∈ range (Sigma.mk i),
    (p1ori7L D In h322 N hT i).Φ ((FF) (a : (MX).Obj)) =
      (p1gbAllB N i.down).lift ((p1ori7L D In h322 N hT i).ϕ a)
        (p1gbAllG N i.down ((p1ori7L D In h322 N hT i).ϕ a)) := by
  rintro _ ⟨z, rfl⟩
  have h1 := congrArg (p1ori7L D In h322 N hT i).Φ (p1oll_F_mk D In h322 N hT k' δ' i z)
  have h2 := p1oll7_Φ D In h322 N hT i ((p1gbAllB N i.down).lift z (p1gbAllG N i.down z))
  have h3 := congrArg (fun y => (p1gbAllB N i.down).lift y (p1gbAllG N i.down y))
    (p1oll7_ϕ D In h322 N hT i z).symm
  exact h1.trans (h2.trans h3)

/-- The evaluations in the summand `O_i`. -/
theorem p1oll_glob_ev (i : (CV).ι) (z' : S2) : ∀ a ∈ range (Sigma.mk i),
    p1olT D In h322 N hT z' (a : (MX).Obj) =
      p1olEvS (p1bz7Ob D i.down ((p1ori7L D In h322 N hT i).ϕ a)) z' := by
  rintro _ ⟨z, rfl⟩
  have h1 : p1olT D In h322 N hT z' (⟨i, z⟩ : (MX).Obj) = p1olEvS (p1bz7Ob D i.down z) z' := rfl
  exact h1.trans (congrArg (fun y => p1olEvS (p1bz7Ob D i.down y) z')
    (p1oll7_ϕ D In h322 N hT i z).symm)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The structures of the fibres in the summand `O_i`. -/
theorem p1oll_glob_J (i : (CV).ι) (a : (MX).Obj) (ha : a ∈ range (Sigma.mk i))
    (q : (p1gbΨ D In h322 i.down).O) (hq : (p1ori7L D In h322 N hT i).ϕ a = q)
    (v : (MX).P ⁻¹' {a}) (w : (p1gbAllB N i.down).p ⁻¹' {q})
    (hw : (p1ori7L D In h322 N hT i).Φ v.1 = w.1) : (p1ori7L D In h322 N hT i).Φ ((JX) a v).1 =
      (p1ollJN D In h322 N J i.down q w).1 := by
  obtain ⟨z, rfl⟩ := ha
  obtain ⟨k, hk⟩ := p1oll_fib_mk D In h322 N hT i z v
  have h1 : k.1 = w.1 := (p1oll7_Φ D In h322 N hT i k.1).symm.trans
    ((congrArg (p1ori7L D In h322 N hT i).Φ hk).symm.trans hw)
  have h2 := congrArg (p1ori7L D In h322 N hT i).Φ (p1oll_JX_mk D In h322 N hT J i z k v hk)
  have h3 := p1oll7_Φ D In h322 N hT i (p1ollJN D In h322 N J i.down z k).1
  have h4 : q = z := hq.symm.trans (p1oll7_ϕ D In h322 N hT i z)
  exact h2.trans (h3.trans (p1oll_JB_congr D In h322 N J i.down h4 k w h1))

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The bundle of the chart `i` in the model over all charts.** -/
theorem p1oll_glob (i : (CV).ι) (y : (p1gbΨ D In h322 i.down).O)
    (h : P1ollIso ((p1gbAllB N i.down).B)
      (fun y => (p1gbAllB N i.down).lift y (p1gbAllG N i.down y))
      (fun z y => p1olEvS (p1bz7Ob D i.down y) z)
      (p1ollJN D In h322 N J i.down) y) :
    P1ollIso (MX).B (FF) (p1olT D In h322 N hT) (fun x v => (JX) x v) (⟨i, y⟩ : (MX).Obj) :=
  P1ollIso.pull (p1ori7L D In h322 N hT i) (f := FF)
    (f' := fun y => (p1gbAllB N i.down).lift y (p1gbAllG N i.down y))
    (T := p1olT D In h322 N hT) (T' := fun z y => p1olEvS (p1bz7Ob D i.down y) z)
    (JF := fun x v => (JX) x v)
    (JF' := p1ollJN D In h322 N J i.down)
    (p1oll_glob_sec D In h322 N hT k' δ' i)
    (p1oll_glob_ev D In h322 N hT i)
    (fun a ha v w hw => p1oll_glob_J D In h322 N hT J i a ha _ rfl v w hw) (mem_range_self y)
    ((congrArg (P1ollIso ((p1gbAllB N i.down).B)
      (fun y => (p1gbAllB N i.down).lift y (p1gbAllG N i.down y))
      (fun z y => p1olEvS (p1bz7Ob D i.down y) z)
      (p1ollJN D In h322 N J i.down)) (p1oll7_ϕ D In h322 N hT i y)).mpr h)

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- **The local data at the smooth glued points of the nodal charts** from the isomorphisms with
the model bundles and the local data on these. -/
theorem p1oll_evLoc (hM : P1olbMain)
    (h : ∀ (i : P1GIdx nN nT nC) (y : (p1gbΨ D In h322 i).O), i ≠ .sm → y ∈ p1ohGlue D i →
      y ∈ (p1g2Psi D i).P.smoothSet →
      P1ollIso ((p1gbAllB N i).B) (fun y => (p1gbAllB N i).lift y (p1gbAllG N i y))
        (fun z y => p1olEvS (p1bz7Ob D i y) z)
        (p1ollJN D In h322 N J i) y) :
    P1olEvLoc D In h322 N hT k' δ' J := by
  rintro ⟨i, y⟩ hR hS hs
  have hi : i.down ≠ .sm := by
    intro hi
    obtain ⟨i⟩ := i
    change i = .sm at hi
    subst hi
    exact hS (mem_range_self y)
  have hy : y ∈ (p1g2Psi D i.down).P.smoothSet := by
    have h1 := ((p1ori7L D In h322 N hT i).mem_smoothSet_iff (mem_range_self y)).1 hs
    exact (congrArg (fun q => q ∈ (p1g2Psi D i.down).P.smoothSet)
      (p1oll7_ϕ D In h322 N hT i y)).mp h1
  exact (p1oll_glob D In h322 N hT k' δ' J i y (h i.down y hi hR hy)).toAt hM _
    (isSection_modelSection (ofProposition_3_39 (FB) (H39)) (CV).Ψ ((IV).dbar (HD))) hs

end Model

p1ord_translate GWMemoir.p1oll_evLoc

/-! ## 2. The charts at the glued points on families of small size -/

/-- **On families of small size every glued point of a nodal chart has a local chart into the model
at a smooth centre.** -/
theorem p1oll_small_charts : P1faSmall fun F => ∀ i (q : (p1g2Psi F.D i).O), i ≠ .sm →
    P1p12Gl F.D i q → ∃ C : P1ggCentre, P1gcChartAt C (p1g2Psi F.D i) q := by
  obtain ⟨hT1, -⟩ := p1nb_D123.choose_spec
  obtain ⟨-, h1N, -⟩ := p1gb10_chart.choose_spec
  have hT1' : ∀ j, (ntA2 p1mob8CT).s0 j = 1 := hT1
  have h1N' : ∀ j, (ntA2 p1mob8CN).s0 j = 1 := h1N
  have hDN := p1n_dense (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0 p1mob8CT.hmono
    (p1nb_glueCharts p1mob8CN) p1mob8CT.hδ p1mob8CT.hδ0
  obtain ⟨r₃, hr₃, hY₃⟩ := p1g18_exists_rad (p1nb_isStdNeck p1mob8CN) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono hDN h1N'
  obtain ⟨r₄, hr₄, hR₄⟩ := p1g39_exists_rad0 (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) hT1'
  obtain ⟨r₅, hr₅, hR₅⟩ := p1g39_exists_rad1 (p1nb_isStdNeck p1mob8CT) p1mob8CT.δ p1mob8CT.h0
    p1mob8CT.hmono (p1nb_dense p1mob8CT) hT1'
  obtain ⟨r₆, hr₆, hC₀, hC₁⟩ := p1g59_exists_radC
  refine ⟨{ p1faOne with
    N := fun _ _ => r₃, hN := fun _ _ => hr₃
    T := fun _ _ => min r₄ r₅, hT := fun _ _ _ _ => lt_min hr₄ hr₅
    C := fun _ _ => r₆, hC := fun _ _ => hr₆ }, fun F hF => ?_⟩
  have hCT := hF.CT
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) q hi hg
  · exact absurd rfl hi
  · obtain ⟨C, R, z, -, hz⟩ := p1g8_N_rep (hβ := isCutoff_stdCutoff) s (F.D.hRN s j) q.down hg
      F.D.δs F.D.h0s F.D.hmonos
    exact p1g34_chartAt_N F.D s j (p1g47_rad18 hY₃ F.D.CT F.D.A F.D.hA F.D.hDN hCT
      (F.NF.hA.trans (by rw [hF.CN])) _ (hF.rN s j)) q ⟨C, R, z, hz⟩
  · obtain ⟨C, R, z, -, hz⟩ := p1g8_T_rep (p1tuLam (F.D.hΛT j) (p1t1In q.down)) (F.D.hRT j)
      (p1off2Pt F.D.CT F.D.hle isCutoff_stdCutoff q.down) hg F.D.δs F.D.h0s F.D.hmonos
    have h0 : P1g39Rad (p1nb_isStdNeck F.D.CT) F.D.CT.δ F.D.CT.h0 F.D.CT.hmono
        (p1nb_dense F.D.CT) (pt 0) (F.D.rT j) := by
      rw [hCT]; exact hR₄.mono ((hF.rT j).trans (min_le_left _ _))
    have h1 : P1g39Rad (p1nb_isStdNeck F.D.CT) F.D.CT.δ F.D.CT.h0 F.D.CT.hmono
        (p1nb_dense F.D.CT) (pt 1) (F.D.rT j) := by
      rw [hCT]; exact hR₅.mono ((hF.rT j).trans (min_le_right _ _))
    exact p1g46_chartAt_T F.D j h0 h1 q ⟨C, R, z, hz⟩
  · obtain ⟨C, R, z, -, hz⟩ := p1g8_C_rep (F.D.hRC s j) isCutoff_stdCutoff (p1cdTau s)
      (p1cuPt q.down) hg.1 hg.2 F.D.δs F.D.h0s F.D.hmonos
    have h0 : P1g52Rad F.D.CC (pt 0) (F.D.rC s j) := by
      change P1g52Rad (p1gCC F.D.CC₀ F.D.CT) (pt 0) (F.D.rC s j)
      rw [hF.CC₀, hCT]; exact hC₀.mono (hF.rC s j)
    have h1 : P1g52Rad F.D.CC (pt 1) (F.D.rC s j) := by
      change P1g52Rad (p1gCC F.D.CC₀ F.D.CT) (pt 1) (F.D.rC s j)
      rw [hF.CC₀, hCT]; exact hC₁.mono (hF.rC s j)
    exact p1g58_chartAt_C F.D F.sig s j h0 h1 q ⟨C, R, z, hz⟩

/-! ## 3. The orientation input -/

/-- **The local data of the evaluations on the families of small size**, from the local data on
the model bundles at the smooth centres. -/
theorem p1oll_small_evIn (hM : P1olbMain) : P1faSmall P1olEvIn :=
  (p1bvg_small_hemi.and p1oll_small_charts).mono fun F h H T hTr _ =>
    ⟨0, 0, p1ordT.p1oll_evLoc F.D H.trans H.h322 H.nodal T hTr 0 0 (p1olJF H) hM
      (p1oll_at F.CF H.trans H.h322 F.hrN F.hrT F.hrC h.1 h.2)⟩

/-- **The evaluations of the glued stable maps carry local complex linear data on families of small
size.** -/
theorem p1oll_evIn : P1faSmall P1olEvIn := p1oll_small_evIn p1olb_main

/-- **The orientation over the glued points of the nodal charts on families of small size**: for
all complex linear bundle transitions there is an orientation over them which is compatible with the
complex one over the smooth chart. -/
theorem p1oll_ori : P1faSmall P1fbOri := p1ol_small_ori p1oll_evIn

end GWMemoir
