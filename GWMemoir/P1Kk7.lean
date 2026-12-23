import GWMemoir.P1Kk6
import GWMemoir.P1Ka4

/-!
# The bundles over two charts with the same twist and two tree charts: the general step

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, §3.6
(Proposition 3.39) and Theorem 1.8.  Two charts with the same twist of the centre, over two
choices of the tree chart, have the same objects: a point `(a, x)` of the first one and the point
`(a, S x)` of the second one have the same section, where `S` is the comparison of the section
spaces, and so the same stable map.  The comparison of the fibres is a constant sc-operator `R`,
followed by the projection of the second chart.

* `p1kk7_neck`, `p1kk7_pair`: the neck blocks and the node pairs of the representatives of one
  section in two tree charts are the same;
* **`p1kk7_proj`**, `p1kk7_projN`: the splicing projections of two tree charts have the
  same invariant sections;
* `p1kk7_map_ext`: a stable map is determined by its domain and its map;
* `p1kk7_half`: the fibre maps `P_a ∘ R` over the maps `(a, x) ↦ (a, S x)`;
* **`p1kk7_locAt`**: the local comparison of the bundles of two such charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace GWMemoir

/-! ## 1. The neck blocks of one section in two tree charts -/

section Neck

variable {m : ℕ} {T : SphTree m} {c : NTCentre T} (C C₀ : NTChart T c)

set_option hygiene false in
local notation "C'" => p1kkRe C C₀

variable {C C₀} (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1)

include h1 h1' in
/-- **The neck blocks of one section in two tree charts are the same.** -/
theorem p1kk7_neck {η : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    {v' : (blocks C₀.A C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (hv' : IsRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v')
    (j : Fin C₀.A.nn) (k : Fin (Module.finrank ℝ E2)) :
    v'.2 (j, k) = v.2 (p1kkNk C C₀ j, k) := by
  obtain ⟨a1, a2⟩ := hv.2 (p1kkNk C C₀ j) k
  obtain ⟨b1, b2⟩ := hv'.2 j k
  have e1 : neckConst (C').ntAtlas j k η = neckConst C.ntAtlas (p1kkNk C C₀ j) k η := by
    change crd k (η (C₀.A.node j)) = crd k (η (C.A.node (p1kkNk C C₀ j)))
    rw [p1kkNk_node]
  have e2 : neckRep (C').ntAtlas j k η = neckRep C.ntAtlas (p1kkNk C C₀ j) k η := by
    funext p
    have h2 : (C').ntAtlas.hol j = C.ntAtlas.hol (p1kkNk C C₀ j) := (p1kkNk_hol C C₀ j).symm
    have h3 : (C').ntAtlas.node j = C.ntAtlas.node (p1kkNk C C₀ j) := (p1kkNk_node C C₀ j).symm
    have h4 : (C').ntAtlas.s0 j = C.ntAtlas.s0 (p1kkNk C C₀ j) := (h1' j).trans (h1 _).symm
    simp only [neckRep, h2, h3, h4, e1]
  refine Prod.ext (b1.trans (e1.trans a1.symm)) (H_ext_ae ?_)
  exact b2.trans ((EventuallyEq.of_eq e2).trans a2.symm)

variable (C) in
lemma p1kk7_node_inj : Injective C.A.node := fun j j' h => by
  by_contra hne
  have h' : C.A.node j ∈ ntGlueCap C.A j' := h ▸ NTGlue.node_mem_ntCap j'
  exact Set.disjoint_left.1 (C.hG.capDisjoint j j' hne) (NTGlue.node_mem_ntCap j) h'

variable (C C₀) in
lemma p1kk7_nodeX (j : Fin T.k) : p1kkNk C C₀ (ntNodeX C₀.A j) = ntNodeX C.A j :=
  p1kk7_node_inj C ((p1kkNk_node C C₀ _).trans ((ntNodeX_spec C₀.A j).trans
    (ntNodeX_spec C.A j).symm))

variable (C C₀) in
lemma p1kk7_nodeY (j : Fin T.k) : p1kkNk C C₀ (ntNodeY C₀.A j) = ntNodeY C.A j :=
  p1kk7_node_inj C ((p1kkNk_node C C₀ _).trans ((ntNodeY_spec C₀.A j).trans
    (ntNodeY_spec C.A j).symm))

include h1 h1' in
/-- **The node pairs of one section in two tree charts are the same.** -/
theorem p1kk7_pair {η : Section E2 T.X} {v : (blocks C.A C.δ C.h0 C.hmono) 0}
    {v' : (blocks C₀.A C.δ C.h0 C.hmono) 0}
    (hv : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v)
    (hv' : IsRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η v')
    (j : Fin T.k) (k : Fin (Module.finrank ℝ E2)) :
    ntPairE (A := C₀.A) C.δ C.h0 C.hmono (ntNodeX C₀.A j) (ntNodeY C₀.A j) 0 k v' =
      ntPairE (A := C.A) C.δ C.h0 C.hmono (ntNodeX C.A j) (ntNodeY C.A j) 0 k v := by
  have hx := p1kk7_neck h1 h1' hv hv' (ntNodeX C₀.A j) k
  have hy := p1kk7_neck h1 h1' hv hv' (ntNodeY C₀.A j) k
  rw [p1kk7_nodeX] at hx
  rw [p1kk7_nodeY] at hy
  change ((v'.2 (ntNodeX C₀.A j, k)).1, (Neck.qPo 3 C.δ C.h0 C.hmono 0 (v'.2 (ntNodeX C₀.A j, k)).2,
      Neck.qNo 3 C.δ C.h0 C.hmono 0 (Neck.reflH 0 0 (v'.2 (ntNodeY C₀.A j, k)).2))) =
    ((v.2 (ntNodeX C.A j, k)).1, (Neck.qPo 3 C.δ C.h0 C.hmono 0 (v.2 (ntNodeX C.A j, k)).2,
      Neck.qNo 3 C.δ C.h0 C.hmono 0 (Neck.reflH 0 0 (v.2 (ntNodeY C.A j, k)).2)))
  rw [hx, hy]

include h1 h1' in
/-- **The splicing projections of two tree charts have the same invariant sections.** -/
theorem p1kk7_proj {β : ℝ → ℝ} (hβ : IsCutoff β) {a : Fin T.k → ℂ} (ha : ‖a‖ < ntSpA1 C)
    (ha' : ‖a‖ < ntSpA1 C') {η : Section E2 T.X} {x : (ntEuSc C) 0} {x' : (ntEuSc C') 0}
    (hv : IsRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x.1)
    (hv' : IsRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) η x'.1)
    (hx : ntProj C hβ a x = x) : ntProj C' hβ a x' = x' := by
  refine (ntProj_eq_self_iff C' hβ ha' x').2 fun j hj k => ?_
  have h := (ntProj_eq_self_iff C hβ ha x).1 hx j hj k
  rw [ntSpPair_apply] at h ⊢
  refine Eq.trans (congrArg _ ?_) h
  exact p1kk7_pair h1 h1' hv hv' j k

end Neck

/-! ## 2. The two-sphere atlases -/

section Two

variable {C C₀ : NTChart sphTree2 ntCentre2} (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1)

set_option hygiene false in
local notation "C'" => p1kkRe C C₀
set_option hygiene false in
local notation "ηA" => p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)
set_option hygiene false in
local notation "ηB" => p1NEta (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')

include h1 h1' in
/-- The splicing projections on the sections of the two-sphere surface, for the atlases of two tree
charts, have the same invariant sections. -/
theorem p1kk7_projN {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha : ‖a‖ < saA1 (p1nb_glueCharts C))
    (ha' : ‖a‖ < saA1 (p1nb_glueCharts C'))
    {x : (p1NEuSc (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C)) 0}
    {x' : (p1NEuSc (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C')) 0} (hη : ηB x' = ηA x)
    (hx : p1NProj (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1nb_glueCharts C)
      (p1nb_sigDisc C) hβ a x = x) :
    p1NProj (p1nb_isStdNeck C') C.δ C.h0 C.hmono (p1nb_dense C') (p1nb_glueCharts C')
      (p1nb_sigDisc C') hβ a x' = x' := by
  by_cases h0 : a = 0
  · subst h0; exact p1NProj_zero _ _ _ _ _ _ _ hβ _
  refine (p1NProj_eq_self_iff _ _ _ _ _ _ _ hβ h0 ha' x').2 fun k => ?_
  have h := (p1NProj_eq_self_iff _ _ _ _ _ _ _ hβ h0 ha x).1 hx k
  have r := (p1nb_isRep_iff C).2 (p1NEta_spec (p1nb_isStdNeck C) C.δ C.h0 C.hmono
    (p1nb_dense C) x).2.2.1
  have r' := (p1nb_isRep_iff C').2 (p1NEta_spec (p1nb_isStdNeck C') C.δ C.h0 C.hmono
    (p1nb_dense C') x').2.2.1
  have hη' : p1NEta (p1nb_isStdNeck C') (C').δ (C').h0 (C').hmono (p1nb_dense C') x' = ηA x := hη
  rw [hη'] at r'
  have e := p1kk7_pair h1 h1' r r' p1nbJ k
  have e1 := congrArg (fun L => L x.1) (p1nb_pair C p1nbJ C.δ C.h0 C.hmono 0 k)
  have e2 := congrArg (fun L => L x'.1) (p1nb_pair C' p1nbJ C.δ C.h0 C.hmono 0 k)
  refine Eq.trans (congrArg _ ?_) h
  exact e2.symm.trans (e.trans e1)

end Two

/-! ## 3. Equal stable maps -/

section Eq

/-- **A stable map is determined by its domain and its map.** -/
lemma p1kk7_map_ext {m k : ℕ} {d : ℝ} {α β : StableMap omS2 m k d} (h : α.dom = β.dom)
    (hu : HEq α.u β.u) : α = β := by
  obtain ⟨D, u, _, _, _, _, _, _⟩ := α
  obtain ⟨D', u', _, _, _, _, _, _⟩ := β
  obtain rfl : D = D' := h
  obtain rfl := eq_of_heq hu
  rfl

/-- The reading of a form along the isomorphism of an object with an equal one. -/
lemma p1kk7_pull {m k : ℕ} {d : ℝ} {α β : StableMap omS2 m k d} (h : α = β)
    (haut : ∀ g : α.Iso α, g = StableMap.Iso.refl α) (f : α.Iso β) (ζ : Form E2 α.dom) :
    HEq ζ (f.symm.φ.pullbackForm ζ) := by
  subst h
  obtain rfl := haut f
  have e : (StableMap.Iso.refl α).symm.φ.pullbackForm ζ = ζ :=
    NodalSurface.Iso.pullbackForm_of_eq_id _ (fun x => rfl) ζ
  rw [e]

end Eq

/-! ## 4. The comparison -/

section Gen

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} {hO : IsScRetract (parDom V W) (univ ×ˢ univ) O}
  {o₀ : O} {Φ : P1FibFam V} {DB : P1BgBase O Φ} {d : ℝ}
  {ob : ULift.{1} O → StableMap omS2 3 3 d}
  {Rp : ∀ y : ULift.{1} O, p1fLU Φ y.down.1.1 → Form E2 (ob y).dom → Prop}
  {W' : ScBanach} {O' : Set ((parDom V W') 0)}
  {hO' : IsScRetract (parDom V W') (univ ×ˢ univ) O'} {o₀' : O'} {Φ' : P1FibFam V}
  {DB' : P1BgBase O' Φ'} {ob' : ULift.{1} O' → StableMap omS2 3 3 d}
  {Rp' : ∀ y : ULift.{1} O', p1fLU Φ' y.down.1.1 → Form E2 (ob' y).dom → Prop}

variable (ob Rp ob' Rp') in
/-- **The data of the comparison in one direction**: over an open set `G` of parameters the points
`(a, x)` and `(a, S x)` have the same object, and `P_a (R v)` represents the form represented by
`v`. -/
structure P1kk7Dat (G : Set ((parDom V W) 0)) (S : ScOperator W W') (R : ScOperator Φ.X Φ'.X) :
    Prop where
  isOpen : IsOpen G
  lt : ∀ y ∈ G, ‖y.1‖ < Φ'.r
  mem : ∀ y ∈ G, y ∈ O → p1kkPar S y ∈ O'
  eq : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'), y.down.1 ∈ G → y'.down.1 = p1kkPar S y.down.1 →
    ob y = ob' y'
  rep : ∀ (y : ULift.{1} O) (y' : ULift.{1} O'), y.down.1 ∈ G → y'.down.1 = p1kkPar S y.down.1 →
    ∀ v t ζ ζ', t.1.down = Φ'.P y.down.1.1 0 (R 0 v.1.down) → HEq ζ ζ' → Rp y v ζ → Rp' y' t ζ'

variable {G : Set ((parDom V W) 0)} {S : ScOperator W W'} {R : ScOperator Φ.X Φ'.X}

/-- **The fibre maps** `P_a ∘ R` near a point. -/
theorem p1kk7_half (H : P1kk7Dat ob Rp ob' Rp' G S R)
    (haut : ∀ y (g : (ob y).Iso (ob y)), g = StableMap.Iso.refl (ob y))
    (hinj : ∀ y y', Nonempty ((ob' y).Iso (ob' y')) → y = y') {q : ULift.{1} O}
    (hq : q.down.1 ∈ G) : P1kaHalf ob Rp ob' Rp' q := by
  have hd := p1nsi_isScDomain (Y := parDom V W) H.isOpen
  have hP := p1by_fib_P (V' := V) (W := W) Φ' H.isOpen (b := fun q => q.1)
    (((ScBanach.fstOp (ScBanach.const V) W).isScSmooth hd)) H.lt
  refine ⟨G, fun q => (Φ'.P q.1 0 : Φ'.X 0 →L[ℝ] Φ'.X 0).comp (R 0), H.isOpen, hq,
    P1BvFib.comp H.isOpen hP (P1BvFib.op H.isOpen R), fun y y' hy hyy => ?_⟩
  have e0 := H.eq y (ULift.up ⟨_, H.mem _ hy y.down.2⟩) hy rfl
  have hy' : y'.down.1 = p1kkPar S y.down.1 := by
    have h : (ULift.up ⟨_, H.mem _ hy y.down.2⟩ : ULift.{1} O') = y' :=
      hinj _ _ (by rw [← e0]; exact hyy)
    rw [← h]
  have ha : y'.down.1.1 = y.down.1.1 := congrArg Prod.fst hy'
  refine ⟨fun ζ _ => ?_, fun t ht f v ζ hv => ?_⟩
  · rw [ha]; exact Φ'.idem _ (H.lt _ hy) _
  · exact H.rep y y' hy hy' v (t v) ζ _ (ht v) (p1kk7_pull (H.eq y y' hy hy') (haut y) f ζ) hv

/-- **The local comparison of the bundles of two charts with the same twist** and two tree
charts. -/
theorem p1kk7_locAt (hA : (p1kaB hO o₀ DB ob Rp).Good) (hB : (p1kaB hO' o₀' DB' ob' Rp').Good)
    (haut : ∀ y (g : (ob y).Iso (ob y)), g = StableMap.Iso.refl (ob y))
    (haut' : ∀ y (g : (ob' y).Iso (ob' y)), g = StableMap.Iso.refl (ob' y))
    (hinj : ∀ y y', Nonempty ((ob y).Iso (ob y')) → y = y')
    (hinj' : ∀ y y', Nonempty ((ob' y).Iso (ob' y')) → y = y')
    {G' : Set ((parDom V W') 0)} {S' : ScOperator W' W} {R' : ScOperator Φ'.X Φ.X}
    (H : P1kk7Dat ob Rp ob' Rp' G S R) (H' : P1kk7Dat ob' Rp' ob Rp G' S' R')
    {q : ULift.{1} O} {q' : ULift.{1} O'} (hq : q.down.1 ∈ G) (hq' : q'.down.1 ∈ G')
    (hqq : q'.down.1 = p1kkPar S q.down.1) :
    P1zbLocAt (p1kaB hO o₀ DB ob Rp) (p1kaB hO' o₀' DB' ob' Rp') q q' := by
  refine p1ka_locAt_of_halves hA hB ?_ (p1kk7_half H haut hinj' hq) (p1kk7_half H' haut' hinj hq')
  refine p1hk4_locAt hO o₀ hO' o₀' univ_prod_univ univ_prod_univ hinj hinj' H.isOpen hq
    (p1kkPar_smooth S H.isOpen) hqq.symm H.mem
    (fun x x' hx hx' => ⟨by rw [H.eq x x' hx hx']; exact StableMap.Iso.refl _⟩) H'.isOpen hq'
    (p1kkPar_smooth S' H'.isOpen) H'.mem
    (fun x x' hx hx' => ⟨by rw [H'.eq x x' hx hx']; exact StableMap.Iso.refl _⟩)

end Gen

end GWMemoir
