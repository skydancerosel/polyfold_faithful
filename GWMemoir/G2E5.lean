import GWMemoir.G2E4

/-!
# Compactness of the set of `J₀`-holomorphic classes, and the inputs of Theorem 1.12

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for the
null-homotopic stable maps of genus `1` with one marked point into `E / Λ`, `Λ` cocompact, and the
family `g2eCharts` with the node chart over `|a| < r`.

The `J₀`-holomorphic objects are the constant maps (`g2e_hol_iff`).  Let `0 < r' < r` and let
`D'_i ⊆ D_i` have compact closure in `D_i` and meet every torus which is not isomorphic to an
`S_a`, `0 < |a| < r'`.  With a compact `K ⊆ E` which maps onto `E / Λ`, every constant map is
isomorphic to a point of one of the compact sets
`{(a, [e]) : |a| ≤ r', e ∈ K}` and `{(τ, [e]) : τ ∈ closure D'_i, e ∈ K}` of the charts.

* `g2eNodePt`, `g2eTorPt`: the points `(a, [e])`, `(τ, [e])`; `g2eNodePt_const`,
  `g2eTorPt_const`: their maps are constant; `g2eNodePt_continuous`, `g2eTorPt_continuous`.
* **`g2eSol_isCompact`**: the set `g2eSol` of the classes of `J₀`-holomorphic objects is compact in
  the natural topology of `|C|`.
* **`g2e_compact`**: `G2cCompact` for every family of bundles with `G2cData` over the charts and
  every local representative with `G2cSec` which vanishes only at `J₀`-holomorphic objects.
* **`g2e_theorem_1_12`**: Theorem 1.12 over this family, with these inputs supplied: bump functions,
  `∂Z = ∅`, compactness, `ev`.
* **`g2e_exists`**: the hypotheses on the charts can be met together, for `E ≠ 0`.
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

/-- Two stable maps with constant maps of the same value and isomorphic domains are isomorphic. -/
theorem g2e_iso_of_const {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ} {α β : StableMap om m k d} {x : Q}
    (hα : α.u = fun _ => x) (hβ : β.u = fun _ => x) (f : α.dom.Iso β.dom) :
    Nonempty (α.Iso β) :=
  ⟨⟨f, fun y => by rw [hα, hβ]⟩⟩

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

/-! ## 1. The constant maps in the charts -/

/-- **The point `(a, [e])`** of the node chart, `e ∈ E` a constant. -/
def g2eNodePt (p : {a : ℂ // ‖a‖ < gwIsoKP_a1 A hF} × E) : G1ydNO L S j hD hF hδ0 hβ :=
  NP (ULift.up ⟨(p.1.1, g1yd_cst hD p.2), p.1.2, g1yd_proj_cst S j hD hF hδ0 hβ p.1.2 p.2⟩)

/-- **The point `(τ, [e])`** of the torus charts, `e ∈ E` a constant. -/
def g2eTorPt (p : G1ybSh × E) : G1ydTO L S j hD hF hδ0 hβ hc1 :=
  PP (g1ye_pt S j hD hF hδ0 hβ hc1 p.1 (g1yd_cst hD p.2) (g1yd_proj_cst S j hD hF hδ0 hβ hc1 p.2))

theorem g2eNodePt_continuous : Continuous (g2eNodePt L S j hD hF hδ0 hβ) := by
  refine (g1ydNP_isLocalScDiffeo L S j hD hF hδ0 hβ).isLocalHomeomorph.continuous.comp ?_
  refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
  exact (continuous_subtype_val.comp continuous_fst).prodMk
    ((LinearMap.continuous_of_finiteDimensional (g1yd_cst hD)).comp continuous_snd)

theorem g2eTorPt_continuous : Continuous (g2eTorPt L S j hD hF hδ0 hβ hc1) := by
  refine (g1ydTP_isLocalScDiffeo L S j hD hF hδ0 hβ hc1).isLocalHomeomorph.continuous.comp ?_
  refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
  exact (g1yb_isOpenEmbedding_val.continuous.comp continuous_fst).prodMk
    ((LinearMap.continuous_of_finiteDimensional (g1yd_cst hD)).comp continuous_snd)

theorem g2eNodePt_a (p : {a : ℂ // ‖a‖ < gwIsoKP_a1 A hF} × E) :
    NA (g2eNodePt L S j hD hF hδ0 hβ p) = p.1.1 := g1ydNa_mk L S j hD hF hδ0 hβ _

theorem g2eTorPt_sh (p : G1ybSh × E) : (TF).sh (g2eTorPt L S j hD hF hδ0 hβ hc1 p) = p.1 :=
  g1ye_sh_mk L S j hD hF hδ0 hβ hc1 _

/-- **The map of `(a, [e])` is constant.** -/
theorem g2eNodePt_const (p : {a : ℂ // ‖a‖ < gwIsoKP_a1 A hF} × E) :
    (NOb (g2eNodePt L S j hD hF hδ0 hβ p)).u = fun _ => torusPi L p.2 := by
  have key : ∀ α β : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0), α = β →
      (β.u = fun _ => torusPi L p.2) → α.u = fun _ => torusPi L p.2 := by
    rintro _ _ rfl h; exact h
  by_cases h : p.1.1 = 0
  · refine key _ _ (g1ydNObj_zero L hsq hskew S j hD hS hF hδ0 hδ hβ _ h) ?_
    exact funext fun y => congrArg (torusPi L) (congrFun (g1yd_eta_cst hD p.2) y)
  · refine key _ _ (g1ydNObj_ne L hsq hskew S j hD hS hF hδ0 hδ hβ _ h) ?_
    exact funext fun y => congrArg (torusPi L) (congrFun
      ((congrArg (gwIsoG_u β p.1.1) (g1yd_eta_cst hD p.2)).trans (gwIsoG_u_const β _ p.2)) y)

/-- **The map of `(τ, [e])` is constant.** -/
theorem g2eTorPt_const (p : G1ybSh × E) :
    ((TF).Psi hsq hskew (δ 0) (g2eTorPt L S j hD hF hδ0 hβ hc1 p)).u =
      fun _ => torusPi L p.2 := by
  have key : ∀ α β : StableMap (torusOmega L J₀ hsq hskew) 1 3 (δ 0), α = β →
      (β.u = fun _ => torusPi L p.2) → α.u = fun _ => torusPi L p.2 := by
    rintro _ _ rfl h; exact h
  refine key _ _ (g1ye_torFam_Psi L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 _) ?_
  exact funext fun y => congrArg (torusPi L) (congrFun (g1yd_G_cst hD hc0 _ p.2) y)

/-! ## 2. Compactness -/

variable {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  {r : ℝ} (hr : 0 < r) (hr1 : r ≤ gwIsoKP_a1 A hF)

local notation "CR" => g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr

section Cpt

variable {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
  [Finite ι] {I : G1ycInv (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr) Λ}
  (H : G1ycData (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr) I)
  {r' : ℝ} (hr' : 0 < r') (hrr : r' < r) {D' : ι → Set G1ybSh}
  (hD'c : ∀ i, IsCompact (closure (D' i))) (hD'D : ∀ i, closure (D' i) ⊆ D i)
  (hcov : G2eCover r' D')

include hr1 hr' hrr hD'c hD'D hcov in
/-- **The set of the classes of the `J₀`-holomorphic objects is compact** in the natural topology
of `|C|`, for `Λ` cocompact. -/
theorem g2eSol_isCompact [hc : Fact L.Cocompact] :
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
  have hlt : ∀ p : Pn, ‖p.1.1‖ < r := fun p => (mem_closedBall_zero_iff.1 p.2.1).trans_lt hrr
  let fn : Pn → (CR none).O := fun p =>
    ⟨g2eNodePt L S j hD hF hδ0 hβ (⟨p.1.1, (hlt p).trans_le hr1⟩, p.1.2), by
      change NA _ ∈ Metric.ball (0 : ℂ) r
      rw [g2eNodePt_a]; exact mem_ball_zero_iff.2 (hlt p)⟩
  have hfn : Continuous fn := ((g2eNodePt_continuous L S j hD hF hδ0 hβ).comp
    (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  let Pt : ι → Set (G1ybSh × E) := fun i => closure (D' i) ×ˢ K
  have hPt : ∀ i, IsCompact (Pt i) := fun i => (hD'c i).prod hK
  let ft : ∀ i, Pt i → (CR (some i)).O := fun i p =>
    ⟨g2eTorPt L S j hD hF hδ0 hβ hc1 p.1, by
      change (TF).sh _ ∈ D i
      rw [g2eTorPt_sh]; exact hD'D i p.2.1⟩
  have hft : ∀ i, Continuous (ft i) := fun i =>
    ((g2eTorPt_continuous L S j hD hF hδ0 hβ hc1).comp continuous_subtype_val).subtype_mk _
  -- the classes
  let Cn : Pn → (g2cGCT H).toGroupoidStr.OrbitSpace := fun p =>
    (CAT).toGroupoidStr.π ((CR none).obj (fn p))
  let Ct : ∀ i, Pt i → (g2cGCT H).toGroupoidStr.OrbitSpace := fun i p =>
    (CAT).toGroupoidStr.π ((CR (some i)).obj (ft i p))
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
          Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF ((ha.trans_lt hrr).trans_le hr1))).Iso
            α.1.dom) → (CAT).toGroupoidStr.π α ∈ range Cn := by
        rintro a ha ⟨f⟩
        let p : Pn := ⟨(a, e), mem_closedBall_zero_iff.2 ha, he⟩
        obtain ⟨h⟩ := g1yf_node_dom L hsq hskew S j hD hS hF hδ0 hδ hβ (fn p).1
        have h' : Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF
            ((ha.trans_lt hrr).trans_le hr1))).Iso (NOb (fn p).1).dom) := by
          have ea : NA (fn p).1 = a := g2eNodePt_a L S j hD hF hδ0 hβ _
          have gen : ∀ (b : ℂ) (hb : ‖b‖ < 1 / 2) (_ : b = a)
              (_ : (g1yf_nd b hb).Iso (NOb (fn p).1).dom),
              Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF
                ((ha.trans_lt hrr).trans_le hr1))).Iso (NOb (fn p).1).dom) := by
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
      · exact ⟨_, (g2e_hol_iff hδ0.le ((CR none).obj (fn p)).2).2
          ⟨_, g2eNodePt_const L hsq hskew S j hD hS hF hδ0 hδ hβ _⟩, rfl⟩
      · obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hz
        exact ⟨_, (g2e_hol_iff hδ0.le ((CR (some i)).obj (ft i p)).2).2
          ⟨_, g2eTorPt_const L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 _⟩, rfl⟩
  rw [hun]
  exact hn.union (isCompact_iUnion ht)

end Cpt

/-! ## 3. The inputs of Theorem 1.12 -/

section Thm

variable {Λ : Type*} [Group Λ] [TopologicalSpace Λ] [IsTopologicalGroup Λ] [T2Space Λ]
  [Finite ι] {F : Option ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {I : G1ycInv (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr) Λ}
  {DD : ∀ i, GwIsoBunData
    (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr i) (F i)}
  {T : G2cCocycle DD} (hH : G2cData I T) {g : ∀ i q, (DD i).rep.L q}
  (hs : G2cSec (subLabel (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite) (torusJ L J₀ hsq) T g)
  (hz : ∀ i q, g i q = 0 →
    ((g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr i).obj q).1.IsHolomorphic
      (torusJ L J₀ hsq))
  (k' : ℕ) (δ' : ℝ)
  {r' : ℝ} (hr' : 0 < r') (hrr : r' < r) {D' : ι → Set G1ybSh}
  (hD'c : ∀ i, IsCompact (closure (D' i))) (hD'D : ∀ i, closure (D' i) ⊆ D i)
  (hcov : G2eCover r' D') [Fact L.Cocompact]

include hr1 hz hr' hrr hD'c hD'D hcov in
/-- **Gromov compactness for the family**: `G2cCompact` for every family of bundles with `G2cData`
over the charts of `g2eCharts` and local representatives with `G2cSec` which vanish only at
`J₀`-holomorphic objects. -/
theorem g2e_compact
    (hcr : G2cCRProps (g2cBdlF hH) (g2c_339 hH) (g2cRepOf hH hs k' δ')
      (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)) :
    G2cCompact (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
      (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH) hcr :=
  (g2e_compact_iff hH hs hz k' δ' hcr).2
    (g2eSol_isCompact L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr hr1 hH.base hr' hrr hD'c
      hD'D hcov)

include hr1 hz hr' hrr hD'c hD'D hcov in
/-- **Memoir Theorem 1.12 for the family** (p. 9; 2021 Theorem 16.6.6): with Propositions 4.7,
4.23, 4.25 on the charts (`h47`, `hch`) and an orientation of index `m' + 1` on the model functor,
admissible perturbations of `∂̄_J` exist, and the integral of `ev^* τ` over the perturbed solution
set does not depend on the perturbation and depends only on the class of the closed form `τ`.  The
bump functions, `∂Z = ∅`, compactness and the sc-smooth map `ev : Z → E / Λ` are those of
`g2eFam_bump`, `g2eFam_boundary`, `g2e_compact` and `g2eEv`. -/
theorem g2e_theorem_1_12
    (h47 : ∀ i, Prop_4_7_section (DD i).B fun q => (DD i).lift q (g i q))
    (hch : ∀ i, ∀ x ∈ (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr i).P.smoothSet,
      ChartProps (B := (DD i).B) (fun q => (DD i).lift q (g i q)) x)
    {m' : ℕ} (o : OrientationRep (g2cSecOf hH hs k' δ' (g2cCR_family hH hs k' δ' h47 hch)))
    (ho : o.a = g2cRep (g2cS_isZhou hH.base) (g2cS_isEffective hH.base) (g2cBdlF hH) (g2c_339 hH)
      (g2cRepOf hH hs k' δ') (g2cRepOf_dbarInDom hH hs k' δ') (g2cBdlC hH)
      (g2cCR_family hH hs k' δ' h47 hch)) (hidx : G2cIndex o (m' + 1)) :
    G2eInvariant hH hs k' δ' (g2cCR_family hH hs k' δ' h47 hch) m' o
      (g2eEv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr hH) :=
  g2eFam_theorem_1_12 hH hs k' δ' _
    (g2eCharts_good L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)
    (g2e_compact L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr hr1 hH hs hz k' δ' hr' hrr hD'c
      hD'D hcov _) o ho hidx _

end Thm

end Family

/-! ## 4. The hypotheses on the charts can be met -/

theorem g2eCover_mono {ι : Type} {D D' : ι → Set G1ybSh} {r r' : ℝ} (h : G2eCover r' D')
    (hr : r' ≤ r) (hD : ∀ i, D' i ⊆ D i) : G2eCover r D := fun τ =>
  (h τ).imp (fun ⟨i, τ', h1, h2⟩ => ⟨i, τ', hD i h1, h2⟩)
    fun ⟨a, h0, h1, h2, h3⟩ => ⟨a, h0, h1, h2.trans_le hr, h3⟩

/-- **Slices with smaller slices inside**: for `0 < r'` finitely many slices `D_i`, `D'_i` with
compact closure in `D_i` which meet the tori not isomorphic to an `S_a`, `0 < |a| < r'`. -/
theorem g2e_exists_slices {r' : ℝ} (hr' : 0 < r') :
    ∃ (ι : Type) (_ : Finite ι) (τ₀ : ι → G1ybSh) (D D' : ι → Set G1ybSh),
      (∀ i, G1ybIsSlice (τ₀ i) (D i)) ∧ (∀ i, IsCompact (closure (D' i))) ∧
      (∀ i, closure (D' i) ⊆ D i) ∧ G2eCover r' D' := by
  obtain ⟨s, D, D', h, hc⟩ := g1yb_finite_cover hr'
  refine ⟨{x // x ∈ s}, inferInstance, fun i => i.1, fun i => D i.1, fun i => D' i.1,
    fun i => (h i.1).1, fun i => (h i.1).2.2.2.1, fun i => (h i.1).2.2.2.2, fun τ => ?_⟩
  exact (hc τ).imp (fun ⟨τ₀, h1, h2⟩ => ⟨⟨τ₀, h1⟩, h2⟩) id

/-- **The hypotheses on the charts can be met together**: for `E ≠ 0`, every lattice `Λ`, every
compatible `J₀` and all weights `0 < δ₀ < δ₁ < …`, `δ₀ < 2π`, there are the data of the charts such
that for all radii `0 < r' < r ≤ a₁` there are finitely many slices `D'_i ⋐ D_i` with the covering
condition for `r'` and the conditions `G1ycData` for the family with radius `r`. -/
theorem g2e_exists {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (L : TorusLattice E) {J₀ : E →L[ℝ] E}
    (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
    (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
    {δ : ℕ → ℝ} (hδ0 : 0 < δ 0) (hmono : StrictMono δ) (hδ : δ 0 < 2 * Real.pi) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hD : SectionsDense A δ hδ0.le hmono) (hS : gwIso2_IsStd A)
      (hF : gwIsoKI_Far A) (β : ℝ → ℝ) (hβ : IsCutoff β) (c : ℂ) (hc0 : c ≠ 0)
      (hc1 : ‖c‖ < gwIsoKP_a1 A hF), 0 < gwIsoKP_a1 A hF ∧
      ∀ (r r' : ℝ) (hr : 0 < r), r ≤ gwIsoKP_a1 A hF → 0 < r' → r' < r →
        ∃ (ι : Type) (_ : Finite ι) (τ₀ : ι → G1ybSh) (D D' : ι → Set G1ybSh)
          (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i)),
          (∀ i, IsCompact (closure (D' i))) ∧ (∀ i, closure (D' i) ⊆ D i) ∧ G2eCover r' D' ∧
          G1ycData (g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)
            (g2eInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr) := by
  obtain ⟨A, -, ⟨S⟩, hS, hF⟩ := gwIsoKW_exists_atlas (E := E) (fun _ => (0 : E))
  obtain ⟨j⟩ := gwIsoK_exists_neck A
  refine ⟨A, S, j, gwIsoKD_sectionsDense A δ hδ0.le hmono hF hS, hS, hF, _, isCutoff_stdCutoff, _,
    g1ya_ast_ne hF, g1ya_ast_lt hF, gwIsoKP_a1_pos hF, fun r r' hr hr1 hr' hrr => ?_⟩
  obtain ⟨ι, hι, τ₀, D, D', hsl, h1, h2, h3⟩ := g2e_exists_slices hr'
  exact ⟨ι, hι, τ₀, D, D', hsl, h1, h2, h3, g2eCharts_data L hsq hskew S j _ hS hF hδ0 hδ
    isCutoff_stdCutoff (g1ya_ast_ne hF) (g1ya_ast_lt hF) hsl hr hr1
      (g2eCover_mono h3 hrr.le fun i => subset_closure.trans (h2 i))⟩

end GWMemoir
