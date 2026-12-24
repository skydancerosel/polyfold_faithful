import GWMemoir.G2E5

/-!
# Bump functions, boundary, evaluation and compactness over the family `g1yfCharts`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
null-homotopic stable maps of genus `1` with one marked point into `E / Λ`, `Λ` cocompact, and the
family `g1yfCharts`: the node chart over the full disc `|a| < a₁`, the torus charts over slices
`D_i`.

* `g1yfCharts_nonempty`: the charts are not empty; **`g2eFull_bump`**, **`g2eFull_boundary`**:
  sc-smooth bump functions and `∂Z = ∅`; `g2eEvFull_π`, `g2eEvFull_node`, `g2eEvFull_tor`: the
  values of `ev`.
* **`g2eSol_isCompact_full`**, **`g2e_compact_full`**: compactness of the set of the classes of the
  `J₀`-holomorphic objects in the natural topology of `|C|`, and `G2cCompact`; the slices contain
  `D'_i ⋐ D_i` which meet the tori not isomorphic to an `S_a`, `0 < |a| < r'`, for some `r' < a₁`.
* **`g2e_theorem_1_12_full`**: Theorem 1.12 over `g1yfCharts` with these inputs supplied.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev Polyfold.PolyfoldClass
  Polyfold.StrongPolyfoldBundle Polyfold.GroupoidalCategory.BasicConstruction
  Polyfold.SBLocalization
open GCT.VectorBundle.StrongPolyfoldBundleConstruction

noncomputable section

namespace GWMemoir

open Neck

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "NP" => g1ydNP L S j hD hF hδ0 hβ
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1
local notation "PP" => g1ydTP L S j hD hF hδ0 hβ hc1
local notation "CAT" => gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite

/-! ## 1. Compactness -/

variable {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))

local notation "CH" => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl

/-- The charts are not empty. -/
instance g1yfCharts_nonempty : ∀ i, Nonempty ((CH) i).O
  | none => ⟨NP (ULift.up (gwIsoLF_o0 S j hD hF hδ0 hβ))⟩
  | some i => g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩

section Cpt

variable {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
  [Finite ι] {I : G1ycInv (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) Λ}
  (H : G1ycData (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) I)
  {r' : ℝ} (hr' : 0 < r') (hrr : r' < gwIsoKP_a1 A hF) {D' : ι → Set G1ybSh}
  (hD'c : ∀ i, IsCompact (closure (D' i))) (hD'D : ∀ i, closure (D' i) ⊆ D i)
  (hcov : G2eCover r' D')

include hr' hrr hD'c hD'D hcov in
/-- **The set of the classes of the `J₀`-holomorphic objects is compact** in the natural topology
of `|C|`, for `Λ` cocompact. -/
theorem g2eSol_isCompact_full [hc : Fact L.Cocompact] :
    IsCompact (X := (g2cGCT H).toGroupoidStr.OrbitSpace)
      (g2eSol (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite) (torusJ L J₀ hsq)) := by
  obtain ⟨K, hK, hKΛ⟩ := hc.out
  have hKs : ∀ x : TorusQ L, ∃ e ∈ K, torusPi L e = x := fun x => by
    obtain ⟨v, rfl⟩ := torus_pi_surjective L x
    obtain ⟨w, hw, hvw⟩ := hKΛ v
    have h := (torus_pi_eq_zero_iff L (v - w)).2 hvw
    rw [map_sub, sub_eq_zero] at h
    exact ⟨w, hw, h.symm⟩
  -- the pieces
  let Pn : Set (ℂ × E) := Metric.closedBall 0 r' ×ˢ K
  have hPn : IsCompact Pn := (isCompact_closedBall _ _).prod hK
  have hlt : ∀ p : Pn, ‖p.1.1‖ < gwIsoKP_a1 A hF := fun p =>
    (mem_closedBall_zero_iff.1 p.2.1).trans_lt hrr
  let fn : Pn → (CH none).O := fun p =>
    g2eNodePt L S j hD hF hδ0 hβ (⟨p.1.1, hlt p⟩, p.1.2)
  have hfn : Continuous fn := (g2eNodePt_continuous L S j hD hF hδ0 hβ).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))
  let Pt : ι → Set (G1ybSh × E) := fun i => closure (D' i) ×ˢ K
  have hPt : ∀ i, IsCompact (Pt i) := fun i => (hD'c i).prod hK
  let ft : ∀ i, Pt i → (CH (some i)).O := fun i p =>
    ⟨g2eTorPt L S j hD hF hδ0 hβ hc1 p.1, by
      change (TF).sh _ ∈ D i
      rw [g2eTorPt_sh]; exact hD'D i p.2.1⟩
  have hft : ∀ i, Continuous (ft i) := fun i =>
    ((g2eTorPt_continuous L S j hD hF hδ0 hβ hc1).comp continuous_subtype_val).subtype_mk _
  -- the classes
  let Cn : Pn → (g2cGCT H).toGroupoidStr.OrbitSpace := fun p =>
    (CAT).toGroupoidStr.π ((CH none).obj (fn p))
  let Ct : ∀ i, Pt i → (g2cGCT H).toGroupoidStr.OrbitSpace := fun i p =>
    (CAT).toGroupoidStr.π ((CH (some i)).obj (ft i p))
  have hCn : Continuous Cn := (g2e_continuous_chart H none).comp hfn
  have hCt : ∀ i, Continuous (Ct i) := fun i => (g2e_continuous_chart H (some i)).comp (hft i)
  have hn : IsCompact (range Cn) :=
    haveI := isCompact_iff_compactSpace.1 hPn
    isCompact_range hCn
  have ht : ∀ i, IsCompact (range (Ct i)) := fun i =>
    haveI := isCompact_iff_compactSpace.1 (hPt i)
    isCompact_range (hCt i)
  have hun : (g2eSol (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite) (torusJ L J₀ hsq) :
      Set (g2cGCT H).toGroupoidStr.OrbitSpace) = range Cn ∪ ⋃ i, range (Ct i) := by
    ext z
    constructor
    · rintro ⟨α, hα, rfl⟩
      obtain ⟨x, hx⟩ := (g2e_hol_iff hδ0.le α.2).1 hα
      obtain ⟨e, he, rfl⟩ := hKs x
      have node : ∀ {a : ℂ} (ha : ‖a‖ ≤ r'),
          Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF (ha.trans_lt hrr))).Iso
            α.1.dom) → (CAT).toGroupoidStr.π α ∈ range Cn := by
        rintro a ha ⟨f⟩
        let p : Pn := ⟨(a, e), mem_closedBall_zero_iff.2 ha, he⟩
        obtain ⟨h⟩ := g1yf_node_dom L hsq hskew S j hD hS hF hδ0 hδ hβ (fn p)
        have h' : Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF
            (ha.trans_lt hrr))).Iso (NOb (fn p)).dom) := by
          have ea : NA (fn p) = a := g2eNodePt_a L S j hD hF hδ0 hβ _
          have gen : ∀ (b : ℂ) (hb : ‖b‖ < 1 / 2) (_ : b = a)
              (_ : (g1yf_nd b hb).Iso (NOb (fn p)).dom),
              Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF
                (ha.trans_lt hrr))).Iso (NOb (fn p)).dom) := by
            rintro b hb rfl g; exact ⟨g⟩
          exact gen _ _ ea h
        obtain ⟨g⟩ := h'
        exact ⟨p, (g1yf_orbit_iff _ _ _).2 (g2e_iso_of_const
          (g2eNodePt_const L hsq hskew S j hD hS hF hδ0 hδ hβ _) hx (g.symm.trans f))⟩
      rcases α.2.2 with ⟨⟨f⟩⟩ | ⟨τ, ⟨f⟩⟩
      · refine Or.inl (node (a := 0) (by rw [norm_zero]; exact hr'.le) ?_)
        rw [g1yf_nd_zero _ rfl]
        exact ⟨f⟩
      · rcases hcov τ with ⟨i, τ', hτ', ⟨g⟩⟩ | ⟨a, ha0, h, ha, ⟨g⟩⟩
        · refine Or.inr (mem_iUnion.2 ⟨i, ?_⟩)
          let p : Pt i := ⟨(τ', e), subset_closure hτ', he⟩
          refine ⟨p, (g1yf_orbit_iff _ _ _).2 (g2e_iso_of_const
            (g2eTorPt_const L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 _) hx ?_)⟩
          have ea : (TF).sh (ft i p).1 = τ' := g2eTorPt_sh L S j hD hS hF hδ0 hβ hc0 hc1 _
          have g' : (g1yb_surf ((TF).sh (ft i p).1)).Iso α.1.dom := by
            rw [ea]; exact g.symm.trans f
          exact g'
        · refine Or.inl (node ha.le ?_)
          rw [g1yf_nd_ne _ ha0]
          exact ⟨g.symm.trans f⟩
    · rintro (⟨p, rfl⟩ | hz)
      · exact ⟨_, (g2e_hol_iff hδ0.le ((CH none).obj (fn p)).2).2
          ⟨_, g2eNodePt_const L hsq hskew S j hD hS hF hδ0 hδ hβ _⟩, rfl⟩
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hz
        exact ⟨_, (g2e_hol_iff hδ0.le ((CH (some i)).obj (ft i p)).2).2
          ⟨_, g2eTorPt_const L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 _⟩, rfl⟩
  rw [hun]
  exact hn.union (isCompact_iUnion ht)

end Cpt

/-! ## 2. The inputs of Theorem 1.12 -/

section Bd

variable {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
  [Countable ι] {F : Option ι → Type 1} [∀ i, NormedAddCommGroup (F i)]
  [∀ i, NormedSpace ℝ (F i)] [∀ i, CompleteSpace (F i)]
  {I : G1ycInv (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) Λ}
  {DD : ∀ i, GwIsoBunData
    (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl i) (F i)}
  {T : G2cCocycle DD} (hH : G2cData I T)

/-- **`Z` has sc-smooth bump functions.** -/
theorem g2eFull_bump : (g2eBun hH).polyfold.AdmitsBumpFunctions :=
  g2eFam_bump hH (g2e_g1yfCharts_good L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)

/-- **`∂Z = ∅`.** -/
theorem g2eFull_boundary : (g2eBun hH).polyfold.boundary = ∅ :=
  g2eFam_boundary hH (g2e_g1yfCharts_good L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)

variable [Fact L.Cocompact]

/-- **`ev([α]) = u(m)`.** -/
theorem g2eEvFull_π (α : (CAT).Obj) :
    ((g2eEvFull L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hH).toFun
      ((CAT).toGroupoidStr.π α)).down = α.1.u (α.1.dom.marked 0) := rfl

/-- **`ev(a, [v]) = [(⊕_a η_v)(m)]`** in the node chart. -/
theorem g2eEvFull_node (x : gwIsoLF_O S j hD hF hδ0 hβ) :
    ((g2eEvFull L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hH).toFun
      ((CAT).toGroupoidStr.π ((CH none).obj (NP x)))).down =
      torusPi L (gwIsoG_u β x.down.1.1 (gwIsoU_eta hD x.down.1.2) (gwIsoT_mark x.down.1.1)) :=
  g2e_val_node_glued L hsq hskew S j hD hS hF hδ0 hδ hβ x

/-- **`ev(τ, [w]) = [(⊕_c η_w)(0)]`** in the torus charts. -/
theorem g2eEvFull_tor (i : ι) (q : g1ya_torO S j hD hF hδ0 hβ hc1) (hq : PP q ∈ (TF).OD (D i)) :
    ((g2eEvFull L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hH).toFun
      ((CAT).toGroupoidStr.π ((CH (some i)).obj ⟨PP q, hq⟩))).down =
      torusPi L (g1ye_fO S j hD hF hδ0 hβ hc0 hc1 q 0) :=
  g2e_val_tor L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 q

end Bd

section Thm

variable {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
  [Finite ι] {F : Option ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {I : G1ycInv (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl) Λ}
  {DD : ∀ i, GwIsoBunData
    (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl i) (F i)}
  {T : G2cCocycle DD} (hH : G2cData I T) {g : ∀ i q, (DD i).rep.L q}
  (hs : G2cSec (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite) (torusJ L J₀ hsq) T g)
  (hz : ∀ i q, g i q = 0 →
    ((g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl i).obj q).1.IsHolomorphic
      (torusJ L J₀ hsq))
  (k' : ℕ) (δ' : ℝ)
  {r' : ℝ} (hr' : 0 < r') (hrr : r' < gwIsoKP_a1 A hF) {D' : ι → Set G1ybSh}
  (hD'c : ∀ i, IsCompact (closure (D' i))) (hD'D : ∀ i, closure (D' i) ⊆ D i)
  (hcov : G2eCover r' D') [Fact L.Cocompact]

include hz hr' hrr hD'c hD'D hcov in
/-- **Gromov compactness for the family**: `G2cCompact` for every family of bundles with `G2cData`
over the charts of `g1yfCharts` and local representatives with `G2cSec` which vanish only at
`J₀`-holomorphic objects. -/
theorem g2e_compact_full
    (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :
    G2cCompact (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
      (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH) hcr :=
  (g2e_compact_iff hH hs hz k' δ' hcr).2
    (g2eSol_isCompact_full L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hH.base hr' hrr hD'c
      hD'D hcov)

include hz hr' hrr hD'c hD'D hcov in
/-- **Memoir Theorem 1.12 for the family** (p. 9; 2021 Theorem 16.6.6): with Propositions 4.7,
4.23, 4.25 on the charts (`h47`, `hch`) and an orientation of index `m' + 1` on the model functor,
admissible perturbations of `∂̄_J` exist, and the integral of `ev^* τ` over the perturbed solution
set does not depend on the perturbation and depends only on the class of the closed form `τ`.  The
bump functions, `∂Z = ∅`, compactness and the sc-smooth map `ev : Z → E / Λ` are those of
`g2eFam_bump`, `g2eFam_boundary`, `g2e_compact` and `g2eEvFull`. -/
theorem g2e_theorem_1_12_full
    (h47 : ∀ i, Prop_4_7_section (DD i).B fun q => (DD i).lift q (g i q))
    (hch : ∀ i, ∀ x ∈ (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl i).P.smoothSet,
      ChartProps (B := (DD i).B) (fun q => (DD i).lift q (g i q)) x)
    {m' : ℕ} (o : OrientationRep (g2cSecOf hH hs k' δ' (g2cCR_family hH hs k' δ' h47 hch)))
    (ho : o.a = g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
      (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)
      (g2cCR_family hH hs k' δ' h47 hch)) (hidx : G2cIndex o (m' + 1)) :
    G2eInvariant hH hs k' δ' (g2cCR_family hH hs k' δ' h47 hch) m' o
      (g2eEvFull L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hH) :=
  g2eFam_theorem_1_12 hH hs k' δ' _
    (g2e_g1yfCharts_good L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl)
    (g2e_compact_full L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hH hs hz k' δ' hr' hrr hD'c
      hD'D hcov _) o ho hidx _

end Thm

end Family

end GWMemoir
