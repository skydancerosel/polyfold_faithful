import GWMemoir.P1Zf9
import GWMemoir.P1CrSepNT
import GWMemoir.P1Fin8

/-!
# Two families of small size: all pairs of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 3.13 (p. 72), for
two families of charts `X`, `Y` on the chosen tree charts (`GWMemoir.P1Zf9`).

* `p1zf_n2_NN`: two ghost-bubble charts, at the nodal points;
* `p1zf_n2_NT`: the nodal points of a ghost-bubble chart and of a chart at `D₁₂₃` are not
  isomorphic;
* `p1zf_gl_of_iso2`: isomorphic objects of two families are both without nodes or both with nodes;
* **`p1zf_cross`**: every chart of `X` and every chart of `Y` are locally comparable (`P1zfLoc`):
  near every pair of points with isomorphic objects the objects correspond under an
  sc-diffeomorphism between open sets;
* **`p1zf_small_fam`**: the conditions hold on all families of small size.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {X Y : P1zfPack} {ρ : P1zfRho}

/-! ## 1. Ghost-bubble charts -/

/-- The local form of the transition of two uniformizers of one category. -/
theorem p1zf_locAt_of_scLocAt {d : ℝ} {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ Φ' : (t4gCat Ob haut).Uniformizer} [Nonempty Φ'.O] [Subsingleton Φ'.G] {q : Φ.O} {q' : Φ'.O}
    (h : P1nstScLocAt Φ Φ' q) (hi : Nonempty (StableMap.Iso (Φ.obj q).1 (Φ'.obj q').1)) :
    P1zfLocAt Φ.P (fun x => (Φ.obj x).1) Φ'.P (fun x => (Φ'.obj x).1) q q' := by
  obtain ⟨W, g, hqW, hW, hd⟩ := h
  obtain ⟨f⟩ := hi
  exact ⟨W, _, g, hd.isOpen_source, hqW, (p1nstTau_eq_of_iso f).symm,
    fun x hx => p1nstTau_iso (hW hx), hd⟩

/-- **Two ghost-bubble charts with one main component and one atlas at the points over `a = 0`.** -/
theorem p1zf_NN_locAt {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    {hA : IsStdNeck A} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {hD : P1NDense hA δ h0 hmono} {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0}
    {β : ℝ → ℝ} {hβ : IsCutoff β} {c c' : p1Conf3} {r r' : ℝ} (s : Fin 3)
    (h : P1NFRad hA δ h0 hmono hD c r) (hS : P1NPSig hA δ h0 hmono hD r)
    (h' : P1NFRad hA δ h0 hmono hD c' r') (hS' : P1NPSig hA δ h0 hmono hD r')
    (h1 : ∀ j, A.s0 j = 1) {R : p1Conf3 → ℝ} (hR : P1ng1Rad hA hD hG hσ hβ R) (hr : r ≤ R c)
    (hr' : r' ≤ R c') (q : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O)
    (q' : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h' hS' h1).O) (hq : q.down.1.1 = 0)
    (hi : Nonempty (StableMap.Iso ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj q).1
      ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h' hS' h1).obj q').1)) :
    P1zfLocAt (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).P
      (fun x => ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj x).1)
      (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h' hS' h1).P
      (fun x => ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h' hS' h1).obj x).1) q q' := by
  -- both charts on the full subcategory on the union of the two images
  let Ob : Unit → Set (StableMap omS2 3 3 (δ 0)) := fun _ =>
    p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ∪ p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h'
  have hN : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h ⊆ ⋃ i, Ob i :=
    subset_union_left.trans (subset_iUnion Ob ())
  have hN' : p1npOb hA δ h0 hmono hD hG hσ hδ0 hβ s h' ⊆ ⋃ i, Ob i :=
    subset_union_right.trans (subset_iUnion Ob ())
  have haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α := by
    intro α hα
    obtain ⟨-, hi | hi⟩ := mem_iUnion.1 hα
    · exact p1nst_haut (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h hS α hi
    · exact p1nst_haut (hG := hG) (hσ := hσ) (hδ0 := hδ0) (hβ := hβ) s h' hS' α hi
  have h₁ : Subsingleton (p1nstN (haut := haut) s h hS h1 hN).G :=
    inferInstanceAs (Subsingleton PUnit)
  have h₂ : Subsingleton (p1nstN (haut := haut) s h' hS' h1 hN').G :=
    inferInstanceAs (Subsingleton PUnit)
  have h₃ : Nonempty (p1nstN (haut := haut) s h' hS' h1 hN').O := ⟨q'⟩
  exact p1zf_locAt_of_scLocAt (p1ng1_scLocAt (haut := haut) s h hS h' hS' h1 hN hN' hR hr hr'
    (q₀ := q) ⟨q', hi⟩ hq) hi

/-- **Two ghost-bubble charts of two families at the nodal points.**  For the same main component
this is the transition of Theorem 3.13; for different main components no objects are isomorphic. -/
theorem p1zf_n2_NN (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (s : Fin 3) (j : Fin X.nN)
    (s' : Fin 3) (j' : Fin Y.nN) : P1zfNodal2 X Y (.N s j) (.N s' j') := by
  intro q q' hq hq' hi
  by_cases hs : s = s'
  · subst hs
    exact p1zf_NN_locAt s (X.E.hRN s j) (X.E.hSN s j) (Y.E.hRN s j') (Y.E.hSN s j') X.E.h1 hX.nn
      (hX.rN₁ s j) (hY.rN₁ s j') q q' (not_not.1 hq) hi
  · obtain ⟨f⟩ := hi
    exfalso
    rcases le_total Y.E.εN X.E.εN with h | h
    · have hc : 2 * X.E.εN + 2 * Y.E.εN ≤ dist (p1Pt (X.E.cN s j) 0) (p1Pt (X.E.cN s j) 2) := by
        have := X.E.hdNN s j
        linarith
      exact (p1es_N_N_empty X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN X.E.hG X.E.hσ
        X.E.CT.hδ0 isCutoff_stdCutoff X.E.h1 (X.E.hRN s j) (X.E.hSN s j) (Y.E.hRN s' j')
        (Y.E.hSN s' j') hs (X.E.hEN s j) (Y.E.hEN s' j') hc q q').false f
    · have hc : 2 * Y.E.εN + 2 * X.E.εN ≤
          dist (p1Pt (Y.E.cN s' j') 0) (p1Pt (Y.E.cN s' j') 2) := by
        have := Y.E.hdNN s' j'
        linarith
      exact (p1es_N_N_empty X.E.hA X.E.CT.δ X.E.CT.h0 X.E.CT.hmono X.E.hDN X.E.hG X.E.hσ
        X.E.CT.hδ0 isCutoff_stdCutoff X.E.h1 (Y.E.hRN s' j') (Y.E.hSN s' j') (X.E.hRN s j)
        (X.E.hSN s j) (Ne.symm hs) (Y.E.hEN s' j') (X.E.hEN s j) hc q' q).false f.symm

/-- **The nodal points of `N_s` and of `T_{j'}` are not isomorphic**: over `a = 0` the sphere with
two marked points of `N_s` has two special points besides the node, and the one of `T_{j'}`
carries three. -/
theorem p1zf_n2_NT (s : Fin 3) (j : Fin X.nN) (j' : Fin Y.nT) :
    P1zfNodal2 X Y (.N s j) (.T j') := by
  intro q q' hq hq' ⟨f⟩
  exfalso
  have ha : q.down.1.1 = 0 := not_not.1 hq
  have ha' : (p1off2Pt Y.E.CT Y.E.hle isCutoff_stdCutoff q'.down).1.1 = 0 := not_not.1 hq'
  have eN := (p1nfObj_zero_dom_u s (X.E.hRN s j) q.down ha).1
  have eT := p1TripObjF_dom_zero (p1tuLam (Y.E.hΛT j') (p1t1In q'.down)) (Y.E.hRT j')
    (p1off2Pt Y.E.CT Y.E.hle isCutoff_stdCutoff q'.down) ha'
  obtain ⟨v, hv⟩ : ∃ v : Fin 3, v ≠ p1NMain s := ⟨p1NGhost s 0, p1es_ghost0_ne_main s⟩
  have key : ∀ (l κ : ℂ) (hl : P1TripLam l κ) (V W : NodalSurface 3), V = p1NDom0 s →
      W = p1TripDom0F l κ hl → V.Iso W → False := by
    intro l κ hl V W eV eW g
    subst eV eW
    exact p1crs_N0_not_same s hv (P1crsSame.iso g.symm (p1crs_T0_same hl _ _))
  exact key _ _ (p1tuLam (Y.E.hΛT j') (p1t1In q'.down)) _ _ eN eT f.φ

/-- **All pairs of nodal charts at the nodal points.** -/
theorem p1zf_n2 (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) : ∀ i i', P1zfNodal2 X Y i i' := by
  rintro (_ | ⟨s, j⟩ | j | ⟨s, j⟩) (_ | ⟨s', j'⟩ | j' | ⟨s', j'⟩)
  · exact fun q q' hq _ _ => absurd trivial hq
  · exact fun q q' hq _ _ => absurd trivial hq
  · exact fun q q' hq _ _ => absurd trivial hq
  · exact fun q q' hq _ _ => absurd trivial hq
  · exact fun q q' _ hq' _ => absurd trivial hq'
  · exact p1zf_n2_NN hX hY s j s' j'
  · exact p1zf_n2_NT s j j'
  · exact p1zf_n2_NC hX hY s j s' j'
  · exact fun q q' _ hq' _ => absurd trivial hq'
  · exact (p1zf_n2_NT s' j' j).symm
  · exact p1zf_n2_TT hX hY j j'
  · exact p1zf_n2_TC hX hY j s' j'
  · exact fun q q' _ hq' _ => absurd trivial hq'
  · exact (p1zf_n2_NC hY hX s' j' s j).symm
  · exact (p1zf_n2_TC hY hX j' s j).symm
  · exact p1zf_n2_CC hX hY s j s' j'

/-! ## 2. The points without nodes -/

/-- The domain at a point without nodes. -/
lemma p1zf_nodes_gl {nN nT nC : ℕ} (D : P1GData2 nN nT nC) {i : P1GIdx nN nT nC}
    {q : (p1g2Psi D i).O} (hq : P1p12Gl D i q) : (p1zfo D i q).dom.nodes = ∅ := by
  by_cases hi : i = .sm
  · subst hi; rfl
  · exact p1pq_nodes_gl D hi hq

/-- **Isomorphic objects of two families are both without nodes or both with nodes.** -/
lemma p1zf_gl_of_iso2 {i : P1GIdx X.nN X.nT X.nC} {i' : P1GIdx Y.nN Y.nT Y.nC}
    {q : (p1g2Psi X.E i).O} {q' : (p1g2Psi Y.E i').O}
    (f : StableMap.Iso (p1zfo X.E i q) (p1zfo Y.E i' q')) (hq : P1p12Gl X.E i q) :
    P1p12Gl Y.E i' q' := by
  by_contra h
  exact (p1pq_isEmpty_nodal Y.E h (α := p1zfo X.E i q) (p1zf_nodes_gl X.E hq)).false f.symm

/-! ## 3. All pairs -/

/-- **The charts of two families are locally comparable**: near every pair of points with isomorphic
objects the objects correspond under an sc-diffeomorphism between open sets. -/
theorem p1zf_cross (hX : P1zfOK ρ X.E) (hY : P1zfOK ρ Y.E) (cX : P1zfCharts X.E)
    (cY : P1zfCharts Y.E) (i : P1GIdx X.nN X.nT X.nC) (i' : P1GIdx Y.nN Y.nT Y.nC) :
    P1zfLoc (p1g2Psi X.E i).P (p1zfo X.E i) (p1g2Psi Y.E i').P (p1zfo Y.E i') := by
  intro q q' hi
  by_cases hq : P1p12Gl X.E i q
  · obtain ⟨f⟩ := id hi
    exact p1zf_locAt_of_charts hi (cX i q hq) (cY i' q' (p1zf_gl_of_iso2 f hq))
  · refine p1zf_n2 hX hY i i' q q' hq (fun hq' => hq ?_) hi
    obtain ⟨f⟩ := hi
    exact p1zf_gl_of_iso2 f.symm hq'

/-! ## 4. Families of small size -/

/-- **There is one system of radius functions**, with the conditions on the charts of all families
which fit a size. -/
theorem p1zf_small_ok : ∃ ρ : P1zfRho, P1faSmall fun F => P1zfOK ρ F.D := by
  obtain ⟨N₁, hN₁, H₁⟩ := p1ng1_exists_rhoN
  obtain ⟨T₁, hT₁, H₂⟩ := p1tt_exists_rhoT
  obtain ⟨T₂, C₂, hT₂, hC₂, H₃⟩ := p1tc1_exists_rho
  obtain ⟨N₃, C₃, hN₃, hC₃, H₄⟩ := p1nc1_exists_rho
  obtain ⟨C₄, hC₄, H₅⟩ := p1cc_exists_rhoC
  refine ⟨⟨N₁, T₁, T₂, C₂, N₃, C₃, C₄⟩, { p1faOne with
    N := fun _ c => min (N₁ c) (N₃ c)
    hN := fun _ c => lt_min (hN₁ c) (hN₃ c)
    T := fun _ c => min (T₁ c) (T₂ c)
    hT := fun _ c _ _ => lt_min (hT₁ c) (hT₂ c)
    C := fun _ c => min (C₂ c) (min (C₃ c) (C₄ c))
    hC := fun _ c => lt_min (hC₂ c) (lt_min (hC₃ c) (hC₄ c)) }, fun F hF => ?_⟩
  exact ⟨H₁ F.D F.NF hF.CT hF.CN, H₂ F.D hF.CT, H₃ F.D hF.CT hF.CC₀,
    H₄ F.D F.NF hF.CT hF.CC₀ hF.CN, H₅ F.D hF.CT hF.CC₀,
    fun s j => (hF.rN s j).trans (min_le_left _ _),
    fun s j => (hF.rN s j).trans (min_le_right _ _),
    fun j => (hF.rT j).trans (min_le_left _ _),
    fun j => (hF.rT j).trans (min_le_right _ _),
    fun s j => (hF.rC s j).trans (min_le_left _ _),
    fun s j => (hF.rC s j).trans ((min_le_right _ _).trans (min_le_left _ _)),
    fun s j => (hF.rC s j).trans ((min_le_right _ _).trans (min_le_right _ _))⟩

/-- **On families of small size every point without nodes has a local chart into the model at a
smooth centre**, the points of the smooth chart included. -/
theorem p1zf_small_charts : P1faSmall fun F => P1zfCharts F.D :=
  p1oll_small_charts.mono fun F H i q hq => by
    by_cases hi : i = .sm
    · subst hi; exact p1zf_sm_chartAt_D F.D q
    · exact H i q hi hq

/-- A family which fits a size, as a family on the chosen tree charts. -/
def p1zfOf {σ : P1faSize} (F : P1FinFam) (hF : P1faFit σ F) : P1zfPack :=
  ⟨F.nN, F.nT, F.nC, F.D, hF.CT, hF.CC₀, p1mob9_A_eq F.NF hF.CN⟩

end GWMemoir
