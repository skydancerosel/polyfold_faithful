import GWMemoir.Torus4ZT2
import GWMemoir.Torus4ZB5

/-!
# The bundle transitions of `W → Z_{0,4}(T^{2n})` from coordinates and two kinds of chart data

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39), with Lemma 3.17 and Theorem 2.55 for the fibres, on the charts of
`GWMemoir.Torus4ZB4`: the smooth chart `none` and the nodal charts `some (s, j)`.

`T4zBCoords` collects the fibre identification:

* a common coordinate space `W` with maps `e_i(x) : L_i(x) → W` and left inverses `r_i(x)`, the
  projections `e_j(y) r_j(y)` fixing the image of `e_i(x)` at isomorphic objects (over `a ≠ 0` of
  a nodal chart, `e = Φ̂(a)` is the fibre part of the chart map into the smooth chart; over
  `a = 0`, the identification of the fibres of the charts of one splitting);
* the sections agree in coordinates: `e_i(x) g_i(x) = e_j(y) g_j(y)` (`Dξ` and `fGlue`);
* **(N)** coordinate data (`MBCoordData`) from every nodal chart into the smooth chart, at the
  points whose object is isomorphic to a smooth one;
* **(Tr)** coordinate data between the nodal charts `(s, j)`, `(s, j')` of one splitting.

The remaining pairs follow (`t4zt_coordData`): the identity on a chart, the inverse of (N) from
the smooth chart, and the composite of (N) with the inverse of (N) for two splittings, through
the smooth object given by the chart maps (`T4gNodeChart`, `a ≠ 0` by `t4g_ne_zero_of_iso_nn`).

* **`t4zt_trans`**: `T4zBTrans` from `T4gNodeChart` for all splittings and `T4zBCoords`.
* `t4zt_coords_witness`: `T4zBCoords` holds on the family without nodal charts (`N = 0`).
* **`memoir_theorem_1_12_torus4_zt`**: `memoir_theorem_1_12_torus4_zb` with `T4zBTrans` replaced
  by `T4zBCoords`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass
open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The coordinate hypothesis -/

section Z

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c : Fin N → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))

local notation "ΨZ" => t4zbΨ L hsq hskew As δs h0s hmonos c hL h322
local notation "DZ" => t4zbD L hsq hskew As δs h0s hmonos c hL h322
local notation "GZ" => t4zbG L hsq hskew As Gs δs h0s hmonos c hL h322

/-- **The fibre identification on the charts of `Z`** (memoir Proposition 3.39 with Lemma 3.17
and Theorem 2.55 for the fibres): a coordinate space `W`, maps `e_i(x) : L_i(x) → W` with left
inverses `r_i(x)` such that `e_j(y) r_j(y)` fixes the image of `e_i(x)` whenever
`Ψ_i(x) ≅ Ψ_j(y)`, under which the sections `Dξ`, `fGlue` agree, with coordinate data
(`MBCoordData`) from every nodal chart into the smooth chart (N) and between the nodal charts
of one splitting (Tr). -/
def T4zBCoords : Prop :=
  ∃ (W : Type 1) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (e : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] W)
    (r : ∀ i (x : (ΨZ i).O), W →L[ℝ] (DZ i).rep.L x),
    (∀ i x v, r i x (e i x v) = v) ∧
    (∀ i x j y, MBRel (ΨZ) i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v) ∧
    (∀ i x j y, MBRel (ΨZ) i x j y → e i x (GZ i x) = e j y (GZ j y)) ∧
    (∀ s j p z, MBRel (ΨZ) (some (s, j)) p none z → MBCoordData e r (some (s, j)) none p) ∧
    (∀ s j j' p p', MBRel (ΨZ) (some (s, j)) p (some (s, j')) p' →
      MBCoordData e r (some (s, j)) (some (s, j')) p)

variable {L hsq hskew As Gs δs h0s hmonos c hL h322}

/-- **Related points of the charts are isomorphic objects.** -/
theorem t4zt_rel_iff {i j : Option (Fin 3 × Fin N)} (x : (ΨZ i).O) (y : (ΨZ j).O) :
    MBRel (ΨZ) i x j y ↔ Nonempty (StableMap.Iso ((t4gZPsi L hsq hskew As δs h0s hmonos c i).obj
      x).1 ((t4gZPsi L hsq hskew As δs h0s hmonos c j).obj y).1) := by
  refine Iff.trans ?_ (t4g_trans_exists_iff (Φ := t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (Φ' := t4gZPsi L hsq hskew As δs h0s hmonos c j) x y)
  unfold MBRel
  rw [GroupoidStr.π_eq_π_iff]
  constructor
  · rintro ⟨φ, hs, ht⟩
    exact ⟨⟨x, φ, y, hs, ht⟩, rfl, rfl⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h.mor, h.src_mor, h.tgt_mor⟩

/-- **A point of a nodal chart related to a point of a nodal chart of another splitting is
related to a point of the smooth chart.** -/
theorem t4zt_exists_sm (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    {s s' : Fin 3} (hss : s ≠ s') {j j' : Fin N} {x : (ΨZ (some (s, j))).O}
    {y : (ΨZ (some (s', j'))).O} (h : MBRel (ΨZ) (some (s, j)) x (some (s', j')) y) :
    ∃ z, MBRel (ΨZ) (some (s, j)) x none z := by
  obtain ⟨f⟩ := (t4zt_rel_iff x y).1 h
  have ha := (t4g_ne_zero_of_iso_nn hss f).1
  obtain ⟨τ, g, hch⟩ := HN s j
  exact ⟨τ x, (t4zt_rel_iff x (τ x)).2 (hch.iso x ha)⟩

/-- **Coordinate data at every pair of isomorphic objects** from (N) and (Tr). -/
theorem t4zt_coordData (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    {W : Type 1} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] W}
    {r : ∀ i (x : (ΨZ i).O), W →L[ℝ] (DZ i).rep.L x}
    (hre : ∀ i x v, r i x (e i x v) = v)
    (hproj : ∀ i x j y, MBRel (ΨZ) i x j y → ∀ v, e j y (r j y (e i x v)) = e i x v)
    (hN : ∀ s j p z, MBRel (ΨZ) (some (s, j)) p none z → MBCoordData e r (some (s, j)) none p)
    (hTr : ∀ s j j' p p', MBRel (ΨZ) (some (s, j)) p (some (s, j')) p' →
      MBCoordData e r (some (s, j)) (some (s, j')) p) :
    ∀ i j (x : (ΨZ i).O) (y : (ΨZ j).O), MBRel (ΨZ) i x j y → MBCoordData e r i j x := by
  have hG := t4zb_hG L hsq hskew As δs h0s hmonos c hL h322
  rintro (_ | ⟨s, j⟩) (_ | ⟨s', j'⟩) x y hxy
  · exact MBCoordData.refl hre none x
  · exact (hN s' j' y x hxy.symm).symm' hre hproj (hG none) hxy.symm
  · exact hN s j x y hxy
  · by_cases hss : s = s'
    · subst hss
      exact hTr s j j' x y hxy
    · obtain ⟨z, hxz⟩ := t4zt_exists_sm HN hss hxy
      refine MBCoordData.trans hproj (k := none) (hN s j x z hxz) fun z' hz' => ?_
      have hyz : MBRel (ΨZ) (some (s', j')) y none z' := hxy.symm.trans hz'
      exact (hN s' j' y z' hyz).symm' hre hproj (hG none) hyz

variable (Gs) in
/-- **The bundle transitions of `W → Z` from the fibre identification**: `T4zBTrans` from the
chart maps of the nodal charts into the smooth chart and `T4zBCoords`. -/
theorem t4zt_trans (HN : ∀ s j, T4gNodeChart L hsq hskew As δs h0s hmonos c s j)
    (H : T4zBCoords L hsq hskew As Gs δs h0s hmonos c hL h322) :
    T4zBTrans L hsq hskew As Gs δs h0s hmonos c hL h322 := by
  obtain ⟨W, _, _, e, r, hre, hproj, hsec, hN, hTr⟩ := H
  exact mb_exists_trans hre hproj _ (t4zb_memS L hsq hskew As δs h0s hmonos c hL h322)
    (t4zb_hG L hsq hskew As δs h0s hmonos c hL h322) (t4zt_coordData HN hre hproj hN hTr) (GZ)
    hsec

end Z

/-! ## 2. A witness -/

section Witness

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c : Fin 0 → T4gNode L)
  (hL : ∀ i j, i ≠ j → T4gLocalTrans _ _ (t4gZPsi L hsq hskew As δs h0s hmonos c i)
    (t4gZPsi L hsq hskew As δs h0s hmonos c j))
  (h322 : Theorem_3_22 (t4gZUC L hsq hskew As δs h0s hmonos c) (gwTransitionData (t4g_theorem_3_13
    (t4g_hG L hsq hskew As δs h0s hmonos c) hL) t4g_csClosed t4g_pointFinite))

local notation "ΨZ" => t4zbΨ L hsq hskew As δs h0s hmonos c hL h322
local notation "DZ" => t4zbD L hsq hskew As δs h0s hmonos c hL h322

/-- The coordinates on the family without nodal charts: the fibre `F₀` itself. -/
def t4ztE0 : ∀ i (x : (ΨZ i).O), (DZ i).rep.L x →L[ℝ] t4zbF L hsq As δs h0s hmonos c none
  | none, x => ((DZ none).rep.L x).subtypeL
  | some (_, j), _ => j.elim0

/-- The inverse coordinates on the family without nodal charts. -/
def t4ztR0 : ∀ i (x : (ΨZ i).O), t4zbF L hsq As δs h0s hmonos c none →L[ℝ] (DZ i).rep.L x
  | none, x => (ContinuousLinearMap.id ℝ _).codRestrict ((DZ none).rep.L x) fun _ =>
      Submodule.mem_top
  | some (_, j), _ => j.elim0

/-- **`T4zBCoords` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zt_coords_witness : T4zBCoords L hsq hskew As Gs δs h0s hmonos c hL h322 := by
  have hG := t4zb_hG L hsq hskew As δs h0s hmonos c hL h322
  refine ⟨t4zbF L hsq As δs h0s hmonos c none, inferInstance, inferInstance,
    t4ztE0 L hsq hskew As δs h0s hmonos c hL h322, t4ztR0 L hsq hskew As δs h0s hmonos c hL h322,
    ?_, ?_, ?_, fun s j => j.elim0, fun s j => j.elim0⟩
  · rintro (_ | ⟨s, j⟩) x v
    · rfl
    · exact j.elim0
  · rintro (_ | ⟨s, j⟩) x (_ | ⟨s', j'⟩) y - v
    · rfl
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0
  · rintro (_ | ⟨s, j⟩) x (_ | ⟨s', j'⟩) y hxy
    · obtain rfl := mb_eq_of_rel (hG none) hxy
      rfl
    · exact j'.elim0
    · exact j.elim0
    · exact j.elim0

end Witness

/-! ## 3. Theorem 1.12 on `Z_{0,4}(T^{2n})` with the bundle transitions from coordinates -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)
  (H0 : ∀ j, T4gNodeSmSc L hsq As δs h0s hmonos (t4zFam L c₀ qs) j)
  (hC : T4zBCoords L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
    (t4fH322s hskew H0))
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "HT" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew H0 s j)) hC
local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) (HT)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL
    hskew H0)
  (t4fH322s hskew H0) (HT)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) (HT) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL
    hskew H0)
  (t4fH322s hskew H0) (HT) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
  (t4fH322s hskew H0) (HT)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew
    H0)
  (t4fH322s hskew H0) (HT) k' δ'
  hδs

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), with
the strong bundle `W → Z` over all charts (Theorem 1.10, Proposition 3.39), the fibre
representation `t4zbFibRep`, `CRProps` and the index `2n + 2` discharged, and the bundle
transitions `T4zBTrans` derived from the fibre identification (`t4zt_trans`).

The hypotheses: the chart maps of `12 | 34` over `a ≠ 0` (`T4gNodeSmSc`), the fibre
identification (`T4zBCoords`), Gromov compactness, an orientation `o` of the canonical
representative, an sc-smooth `ev = (ev₁, γ)`, and the sheet formula at `τ = vol_Λ ⊗ b`
(`T4fSheet`).  Then bump functions and `∂Z = ∅` hold, and there is a control pair `(n, U')`
such that every admissible perturbation inherited from `o` gives
`∫_{S(∂̄_{J₀}, P)} ev^*τ = covol(Λ) · 1`, which is not `0`. -/
theorem memoir_theorem_1_12_torus4_zt [Fact L.Cocompact]
    (hcs : GromovCompactness (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ))
    (o : OrientationRep (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (TF) (LF) (FbZ) (PZ) (cZ)) rfl _
      (dbarFunctor_mem_fredholm (hZ)).1)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_gamma L hsq hskew As δs h0s hmonos c₀ qs H0 (hZ) hcs o ho
    (torus4_zb_index_4_6 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (t4fHL hskew H0)
      (t4fH322s hskew H0) (HT) k' δ' hδs o ho) ev hev hm₀ hsheet

end Final

end GWMemoir
