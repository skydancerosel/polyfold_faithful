import GWMemoir.G1YF3
import GWMemoir.G2E1

/-!
# The family with the node chart over `|a| < r`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 1.5 (p. 5),
Theorem 3.13 (p. 71), Theorem 3.22 (p. 75), Theorem 1.12 (p. 9), for the null-homotopic stable maps
of genus `1` with one marked point into `Q = E / Λ` (`GWMemoir.G1YF2`).

* `g2e_lamCont_slice`, `g2e_lamSep_slice`, **`g2e_loc_slice`**: the multiplier at the marked point
  and the local transition property pass to a slice of a uniformizer.
* **`g2eCharts r`**, `0 < r ≤ a₁`: the node chart over `|a| < r` and the torus charts over slices
  `D_i`; `g2eInv`: the multiplier as invariant with values in `ℂˣ`.
* **`g2eCharts_closed`**: the closure condition: `|a| < r` is a locally compact space of shapes, and
  isomorphism of the domains is a closed relation between the shapes.
* **`g2eCharts_cov`**, **`g2eCharts_data`**: the covering and the conditions `G1ycData`, if the
  slices meet all tori which are not isomorphic to an `S_a`, `0 < |a| < r`.
* **`g2e_chartGood_node`**, **`g2e_chartGood_tor`**, **`g2eCharts_good`**: the charts have
  degeneracy index `0` and charts with dominated norms (`P1ChartGood`), for this family and for
  the family `g1yfCharts` over `|a| < a₁` (`g2e_g1yfCharts_good`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

local notation "SL2" => Matrix.SpecialLinearGroup (Fin 2) ℤ

/-! ## 1. Slices and the multiplier -/

section Slice

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {k : ℕ} {d : ℝ}
  {Ob : Set (StableMap om 1 k d)} {hfin : ∀ α ∈ Ob, ∀ β ∈ Ob, Finite (StableMap.Iso α β)}
  {Φ Φ' : (gwSub Ob hfin).Uniformizer}

theorem g2e_lamCont_slice (h : G1yeLamCont Φ) (s : G1ycSl Φ) : G1yeLamCont s.unif := fun g =>
  (h (show s.H from g).1).comp continuous_subtype_val

theorem g2e_lamSep_slice (h : G1yeLamSep Φ) (s : G1ycSl Φ) : G1yeLamSep s.unif := fun g q hq hl =>
  Subtype.ext (h (show s.H from g).1 (show s.V from q).1 (congrArg Subtype.val hq) hl)

/-- **The local transition property passes to a slice of the source.** -/
theorem g2e_loc_slice (h : G1yeLoc Φ Φ') (s : G1ycSl Φ) : G1yeLoc s.unif Φ' := by
  intro a
  obtain ⟨V, τ, g, c, -, hs, hd, hc, ha⟩ :=
    h ⟨(show s.V from a.src).1, a.mor, a.tgt, a.src_mor, a.tgt_mor⟩
  have d := (MPolyfold.isScDiffeoOn_subtypeVal (P := Φ.P) s.isOpen).comp_inter hd
  refine ⟨_, _, _, fun v => c (show s.V from v).1, d.isScSmoothOn.isOpen, ⟨mem_univ _, hs⟩,
    d.image_eq.symm ▸ d, hc.comp continuous_subtype_val.continuousOn fun v hv => hv.2,
    fun v hv => ?_⟩
  obtain ⟨b, h1, h2, h3⟩ := ha (show s.V from v).1 hv.2
  exact ⟨⟨v, b.mor, b.tgt, b.src_mor.trans (congrArg Φ.obj h1), b.tgt_mor⟩, rfl, h2, h3⟩

end Slice

/-! ## 2. The family -/

section Family

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β) {c : ℂ}
  (hc0 : c ≠ 0) (hc1 : ‖c‖ < gwIsoKP_a1 A hF)

local notation "NOb" => g1ydNObj L hsq hskew S j hD hS hF hδ0 hδ hβ
local notation "NA" => g1ydNa L S j hD hF hδ0 hβ
local notation "TF" => g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1
local notation "MN" => g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ

variable {ι : Type} {τ₀ : ι → G1ybSh} {D : ι → Set G1ybSh} (hsl : ∀ i, G1ybIsSlice (τ₀ i) (D i))
  {r : ℝ} (hr : 0 < r)

set_option quotPrecheck false in
local notation "MT" => fun i z (_ : (g1ye_torFam L S j hD hS hF hδ0 hβ hc0 hc1).sh z ∈ D i) =>
  g1yf_tor_mem L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 z

/-- The slice `|a| < r` of the node chart, for the full subcategory on `g1yfOb`. -/
abbrev g2eNodeSl : G1ycSl (g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl none) :=
  g1ydN_slice L hsq hskew S j hD hS hF hδ0 hδ hβ g1yfOb_finite
    (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ) hr

/-- **The family with radius `r`**: the node chart over `|a| < r` and the torus charts over the
slices `D_i`. -/
def g2eCharts : Option ι → (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).Uniformizer
  | none => (g2eNodeSl L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr).unif
  | some i => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl (some i)

local notation "CH" => g1yfCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl
local notation "CR" => g2eCharts L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr

/-- The node chart over `|a| < r` is `g1ydN_unifR`. -/
theorem g2eCharts_none : CR none = g1ydN_unifR L hsq hskew S j hD hS hF hδ0 hδ hβ g1yfOb_finite
    (g1yf_node_mem L hsq hskew S j hD hS hF hδ0 hδ hβ) hr := rfl

theorem g2eCharts_some (i : ι) : CR (some i) = CH (some i) := rfl

theorem g2eCharts_lamCont : ∀ i, G1yeLamCont (CR i)
  | none => g2e_lamCont_slice (g1yeCharts_lamCont L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1
      g1yfOb_finite hsl MN MT none) _
  | some i => g1yeCharts_lamCont L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1
      g1yfOb_finite hsl MN MT
        (some i)

theorem g2eCharts_lamSep : ∀ i, G1yeLamSep (CR i)
  | none => g2e_lamSep_slice (g1yeCharts_lamSep L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1
      g1yfOb_finite hsl MN MT none) _
  | some i => g1yeCharts_lamSep L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1
      g1yfOb_finite hsl MN MT
        (some i)

/-- **The multiplier at the marked point as an invariant of the family.** -/
def g2eInv : G1ycInv (CR) ℂˣ :=
  g1yeInv _ (g2eCharts_lamCont L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)
    (g2eCharts_lamSep L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)

local notation "IR" => g2eInv L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr

/-- **The local transition property of the family**, for every pair in one of the two orders. -/
theorem g2eCharts_loc : ∀ i i' : Option ι, i ≠ i' → G1ycLoc (IR) i i' ∨ G1ycLoc (IR) i' i
  | none, none => fun h => absurd rfl h
  | none, some i' => fun _ => Or.inl (g1yeInv_loc (g2e_loc_slice
      (g1ye_node_tor_loc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite (hsl i') MN
        (MT i')) _))
  | some i, none => fun _ => Or.inr (g1yeInv_loc (g2e_loc_slice
      (g1ye_node_tor_loc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite (hsl i) MN
        (MT i)) _))
  | some i, some i' => fun _ => Or.inl (g1yeInv_loc
      (g1ye_torUnif_loc L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 g1yfOb_finite (hsl i) (hsl i')
        (MT i) (MT i')))

/-! ## 3. Shapes and closure -/

/-- The spaces of shapes: `{|a| < r}` for the node chart, `D_i` for the torus charts. -/
def G2eB (r : ℝ) (D : ι → Set G1ybSh) : Option ι → Type
  | none => {a : ℂ // ‖a‖ < r}
  | some i => D i

instance g2eB_top (r : ℝ) (D : ι → Set G1ybSh) (i : Option ι) : TopologicalSpace (G2eB r D i) :=
  match i with
  | none => inferInstanceAs (TopologicalSpace {a : ℂ // ‖a‖ < r})
  | some i => inferInstanceAs (TopologicalSpace (D i))

variable (hr1 : r ≤ gwIsoKP_a1 A hF)

/-- The inclusion of the shapes of the family into those of the family over `|a| < a₁`. -/
def g2eBIn : ∀ i : Option ι, G2eB r D i → G1yfB hF D i
  | none, a => ⟨a.1, a.2.trans_le hr1⟩
  | some _, τ => τ

theorem g2eBIn_cont : ∀ i : Option ι, Continuous (g2eBIn (D := D) hF hr1 i)
  | none => continuous_subtype_val.subtype_mk _
  | some _ => continuous_id

/-- The shape of a point of a chart. -/
def g2eSh : ∀ i : Option ι, (CR i).O → G2eB r D i
  | none, z => ⟨NA z.1, mem_ball_zero_iff.1 z.2⟩
  | some _, z => ⟨(TF).sh z.1, z.2⟩

theorem g2eSh_cont : ∀ i : Option ι,
    Continuous (g2eSh L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr i)
  | none => ((g1ydNa_continuous L S j hD hF hδ0 hβ).comp continuous_subtype_val).subtype_mk _
  | some _ => ((TF).sh_cont.comp continuous_subtype_val).subtype_mk _

/-- **The shapes of the family.** -/
def g2eChartsShape : G1ycShape (CR) :=
  g1yfShape g1yfOb_finite (G2eB r D)
    (g2eSh L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)
    (g2eSh_cont L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)
    (fun i b => g1yfSurf hF i (g2eBIn hF hr1 i b))
    (fun i => match i with
      | none => fun z => g1yf_node_dom L hsq hskew S j hD hS hF hδ0 hδ hβ z.1
      | some _ => fun _ => ⟨NodalSurface.Iso.refl _⟩)
    (fun i => match i with
      | none => fun a α h => by
          obtain ⟨z, hz, hf⟩ := g1yf_node_over L hsq hskew S j hD hS hF hδ0 hδ hβ
            (a.2.trans_le hr1) α.1 α.2.1 h
          exact ⟨⟨z, mem_ball_zero_iff.2 (by rw [hz]; exact a.2)⟩, Subtype.ext hz, hf⟩
      | some i => fun τ α h => by
          obtain ⟨z, hz, hf⟩ :=
            g1yf_tor_over L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 α.1 α.2.1 h
          exact ⟨⟨z, by change (TF).sh z ∈ D i; rw [hz]; exact τ.2⟩, Subtype.ext hz, hf⟩)

include hsl in
theorem g2eB_locallyCompact : ∀ i : Option ι, LocallyCompactSpace (G2eB r D i)
  | none => (isOpen_lt continuous_norm continuous_const :
      IsOpen {a : ℂ | ‖a‖ < r}).locallyCompactSpace
  | some i => (hsl i).isOpen.locallyCompactSpace

include hr1 in
/-- **The closure condition for the family.** -/
theorem g2eCharts_closed : G1ycClosed (CR) := by
  let SS := g2eChartsShape L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr hr1
  have : ∀ i, WeaklyLocallyCompactSpace (SS.B i) := fun i =>
    haveI : LocallyCompactSpace (SS.B i) := g2eB_locallyCompact hsl i
    inferInstance
  refine SS.closed fun i i' => ?_
  have hc : Continuous fun p : G2eB r D i × G2eB r D i' =>
      (g2eBIn (D := D) hF hr1 i p.1, g2eBIn (D := D) hF hr1 i' p.2) :=
    ((g2eBIn_cont hF hr1 i).comp continuous_fst).prodMk
      ((g2eBIn_cont hF hr1 i').comp continuous_snd)
  exact (g1yf_rel_isClosed (D := D) hF i i').preimage hc

/-! ## 4. Covering and the conditions -/

/-- The slices meet every torus which is not isomorphic to an `S_a`, `0 < |a| < r`. -/
def G2eCover (r : ℝ) (D : ι → Set G1ybSh) : Prop :=
  ∀ τ : G1ybSh, (∃ i, ∃ τ' ∈ D i, Nonempty ((g1yb_surf τ).Iso (g1yb_surf τ'))) ∨
    ∃ (a : ℂ) (h0 : a ≠ 0) (h : ‖a‖ < 1 / 2), ‖a‖ < r ∧
      Nonempty ((g1yb_surf τ).Iso (gwIsoT_surf h0 h))

include hr1 in
/-- **The covering.** -/
theorem g2eCharts_cov (hcov : G2eCover r D) : G1ycCov (CR) := by
  have node : ∀ (α : (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).Obj) {a : ℂ}
      (ha : ‖a‖ < r),
      Nonempty ((g1yf_nd a (gwIsoKP_a1_half hF (ha.trans_le hr1))).Iso α.1.dom) → ∃ i q,
        (gwSub (g1yfOb L hsq hskew (δ 0)) g1yfOb_finite).toGroupoidStr.Isomorphic α
          ((CR i).obj q) := by
    intro α a ha h
    obtain ⟨z, hz, ⟨f⟩⟩ := g1yf_node_over L hsq hskew S j hD hS hF hδ0 hδ hβ
      (ha.trans_le hr1) α.1 α.2.1 h
    exact ⟨none, ⟨z, mem_ball_zero_iff.2 (by rw [hz]; exact ha)⟩,
      (g1yf_isomorphic_iff _ _ _).2 ⟨f.symm⟩⟩
  intro α
  rcases α.2.2 with ⟨⟨f⟩⟩ | ⟨τ, ⟨f⟩⟩
  · refine node α (a := 0) (by rw [norm_zero]; exact hr) ?_
    rw [g1yf_nd_zero _ rfl]
    exact ⟨f⟩
  · rcases hcov τ with ⟨i, τ', hτ', ⟨g⟩⟩ | ⟨a, ha0, h, ha, ⟨g⟩⟩
    · obtain ⟨z, hz, ⟨e⟩⟩ := g1yf_tor_over L hsq hskew S j hD hS hF hδ0 hβ hc0 hc1 α.1 α.2.1
        ⟨g.symm.trans f⟩
      exact ⟨some i, ⟨z, by change (TF).sh z ∈ D i; rw [hz]; exact hτ'⟩,
        (g1yf_isomorphic_iff _ _ _).2 ⟨e.symm⟩⟩
    · refine node α ha ?_
      rw [g1yf_nd_ne _ ha0]
      exact ⟨g.symm.trans f⟩

include hr1 in
/-- **The conditions `G1ycData` for the family with radius `r`**, `0 < r ≤ a₁`, for `E ≠ 0` and
finitely many slices with `G2eCover r D`. -/
theorem g2eCharts_data [Nontrivial E] [Finite ι] (hcov : G2eCover r D) : G1ycData (CR) (IR) where
  cov := g2eCharts_cov L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr hr1 hcov
  loc := g2eCharts_loc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr
  closed := g2eCharts_closed L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr hr1
  pf := g1ycPF_of_finite
  sc i := match i with
    | none => g1ydN_unifR_secondCountable L hsq hskew S j hD hS hF hδ0 hδ hβ g1yfOb_finite MN hr
    | some i => g1yeCharts_sc L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite hsl MN MT
        (some i)
  tf i := match i with
    | none => g1ydN_unifR_faithful L hsq hskew S j hD hS hF hδ0 hδ hβ g1yfOb_finite MN hr
    | some i => g1yeCharts_tf L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 g1yfOb_finite hsl MN MT
        (some i)

/-! ## 5. Degeneracy index and norms of the charts -/

/-- The section space `H^{3,δ₀}_c` is dominated by a Hilbert norm. -/
theorem g2e_quad :
    QuadDominated (((ScBanach.const ℂ).prod (sectionSc A δ h0 hmono hD)) 0) :=
  QuadDominated.prod (quadDominated_of_finiteDimensional ℂ)
    (quadDominated_ofSubspace (quadDominated_blocks A δ h0 hmono) _)

/-- **The node chart `{(a, [v])}` has `d = 0` and dominated norms.** -/
theorem g2e_chartGood_node : P1ChartGood (g1ydNPoly L S j hD hF hδ0 hβ) :=
  g2e_chartGood_quot (g1ydNLat L S j hD hF hδ0 hβ) (gwIsoLS_isScRetract_core S j hβ hF hD hδ0)
    univ_prod_univ (g2e_quad hD) (gwIsoLF_o0 S j hD hF hδ0 hβ)

/-- **The torus chart `{(τ, [w])}` has `d = 0` and dominated norms.** -/
theorem g2e_chartGood_tor : P1ChartGood (g1ydTPoly L S j hD hF hδ0 hβ hc1) :=
  g2e_chartGood_quot (g1ydTLat L S j hD hF hδ0 hβ hc1) (g1ya_tor_isScRetract S j hD hF hδ0 hβ hc1)
    univ_prod_univ (g2e_quad hD) (g1ya_tor_o0 S j hD hF hδ0 hβ hc1)

/-- **`P1ChartGood` for the family over `|a| < a₁`.** -/
theorem g2e_g1yfCharts_good : ∀ i, P1ChartGood (CH i).P
  | none => g2e_chartGood_node L S j hD hF hδ0 hβ
  | some i =>
      haveI := g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩
      p1hm_chartGood ((TF).isOpen_OD (hsl i)) (g2e_chartGood_tor L S j hD hF hδ0 hβ hc1)

/-- **`P1ChartGood` for the family with radius `r`.** -/
theorem g2eCharts_good : ∀ i, P1ChartGood (CR i).P
  | none => g2e_chartGood_slice (g2eNodeSl L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr)
      (g2e_chartGood_node L S j hD hF hδ0 hβ)
  | some i => g2e_g1yfCharts_good L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl (some i)

/-- The charts are not empty. -/
instance g2eCharts_nonempty : ∀ i, Nonempty (CR i).O
  | none => (g2eNodeSl L hsq hskew S j hD hS hF hδ0 hδ hβ hc0 hc1 hsl hr).nonempty
  | some i => g1ye_torFam_nonempty L S j hD hS hF hδ0 hβ hc0 hc1 ⟨τ₀ i, (hsl i).mem⟩

end Family

end GWMemoir
