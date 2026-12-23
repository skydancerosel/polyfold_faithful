import GWMemoir.P1Hm1

/-!
# The polyfold structure for a family of charts with any index type

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.6, 3.13, 3.22 and
Definition 3.26, read against the 2021 book, Properties (19.3), Theorems 19.2.2, 19.5.3.

`Φ_i`, `i ∈ κ`, is a family of uniformizers with trivial groups on `𝒞 = t4gCat Ob haut` as in
`GWMemoir.P1Hm1`; the index type `κ` is arbitrary.

* `p1hmUC Φ`: the uniformizer construction `F(α) = {Φ_i : Φ_i is at α}`; `p1hmUC_t4g`: for the
  charts `t4gPsi` it is `t4gUC`;
* `p1hmHB`: Proposition 3.10, in the form "every isomorphism class meets a chart";
* **`p1hm_theorem_3_13_iff`**, **`p1hm_theorem_3_13`**: Theorem 3.13;
* `P1hmPF`, **`p1hm_pointFinite`**: the family is point-finite if every point of `Z` lies in
  finitely many charts;
* **`p1hmTD`**: transition data without a finiteness condition: with trivial groups a transition is
  defined on the whole overlap of two charts;
* **`p1hm_natTop`**: for every transition data the natural topology is `p1hmTop Φ`;
* **`p1hm_theorem_3_22`**, `p1hm_theorem_3_22_iff`, **`p1hm_theorem_1_6_sc`**: Theorem 3.22 and the
  second countability, for every transition data;
* **`p1hm_polyfold`**: the polyfold structure for every transition data;
  **`p1hm_polyfold_pf`**: the conclusion of `t4g_polyfold_structure` for a point-finite family with
  any index type.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {om : SymplecticForm E Q} {m k : ℕ} {d : ℝ}

variable {ι : Type} {Ob : ι → Set (StableMap om m k d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-! ## 1. The construction -/

section Fam

variable {κ : Type*} (Φ : κ → (t4gCat Ob haut).Uniformizer)

/-- **The uniformizer construction** `F(α) = {Φ_i : Φ_i is at α}` (2021 Definition 19.1.3). -/
def p1hmUC : (t4gCat Ob haut).UniformizerConstruction where
  F α := {Ψ | ∃ i, Ψ = Φ i ∧ (Φ i).IsAt α}
  isAt _ _ := by
    rintro ⟨i, rfl, h⟩
    exact h

/-- For the charts of `t4gUC` this is `t4gUC`. -/
theorem p1hmUC_t4g (hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β))
    (Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer) :
    p1hmUC (t4gPsi Ob haut hfin Ψ) = t4gUC Ob haut hfin Ψ := rfl

/-- **Core-smoothness for `p1hmUC`**: the domain of the germ is open. -/
def p1hmCS : CSPred (p1hmUC Φ) := fun _ _ _ V => IsOpen V

variable {Φ}

/-- **Memoir Proposition 3.10**, on isomorphism classes. -/
theorem p1hmHB (hcov : P1hmCov Φ) : (p1hmUC Φ).HasClassUniformizers := fun z => by
  obtain ⟨i, x, h⟩ := hcov.surj z
  exact ⟨(Φ i).obj x, h, Φ i, i, rfl, x, rfl⟩

theorem p1hmUC_unif (Ψ : (p1hmUC Φ).Unif) : ∃ i, Ψ.1 = Φ i :=
  let ⟨_, _, i, h, _⟩ := Ψ
  ⟨i, h⟩

theorem p1hmUC_subsingleton (hG : ∀ i, Subsingleton (Φ i).G) (Ψ : (p1hmUC Φ).Unif) :
    Subsingleton Ψ.1.G := by
  obtain ⟨i, e⟩ := p1hmUC_unif Ψ
  rw [e]
  exact hG i

/-- **`CSClosed`** for `p1hmCS`. -/
theorem p1hm_csClosed : CSClosed (p1hmUC Φ) (p1hmCS Φ) where
  hat _ _ := isOpen_univ
  transl _ _ _ _ _ h := h
  inv _ _ _ _ _ _ _ _ hd := hd.isOpen_target
  comp _ _ _ _ _ _ _ _ _ _ h1 h1' _ _ hc := hc.isOpen_inter_preimage h1 h1'

/-- The local transition property for the members of the construction. -/
theorem P1hmLoc.unif (hL : P1hmLoc Φ) (Ψ Ψ' : (p1hmUC Φ).Unif) :
    T4gLocalTrans Ob haut Ψ.1 Ψ'.1 := by
  obtain ⟨i, e⟩ := p1hmUC_unif Ψ
  obtain ⟨j, e'⟩ := p1hmUC_unif Ψ'
  rw [e, e']
  exact hL i j

/-! ## 2. Theorem 3.13 -/

/-- **Memoir Theorem 3.13 is the local transition property of all pairs.** -/
theorem p1hm_theorem_3_13_iff (hG : ∀ i, Subsingleton (Φ i).G) :
    Theorem_3_13 (p1hmUC Φ) (p1hmCS Φ) ↔ P1hmLoc Φ := by
  constructor
  · intro H i j h
    have hi : ∃ α, Φ i ∈ (p1hmUC Φ).F α := ⟨(Φ i).obj h.src, i, rfl, h.src, rfl⟩
    have hj : ∃ α, Φ j ∈ (p1hmUC Φ).F α := ⟨(Φ j).obj h.tgt, j, rfl, h.tgt, rfl⟩
    obtain ⟨V, Φg, hVo, hsV, hΦs, hsrc, ⟨g, hd⟩, -⟩ := (H ⟨_, hi⟩ ⟨_, hj⟩ h).1
    refine ⟨V, fun q => (Φg q).tgt, g, hVo, hsV, by change (Φg h.src).tgt = h.tgt; rw [hΦs],
      fun q hq => ?_, hd⟩
    exact (t4g_trans_exists_iff q (Φg q).tgt).1 ⟨Φg q, hsrc q hq, rfl⟩
  · intro hL Ψ Ψ' h
    have := p1hmUC_subsingleton hG Ψ'
    refine ⟨?_, fun V₁ Φ₁ V₂ Φ₂ g₁ g₂ => ⟨V₁ ∩ V₂, g₁.1.inter g₂.1, ⟨g₁.2.1, g₂.2.1⟩,
      subset_rfl, fun z hz => t4g_trans_eq_of_src
        ((g₁.2.2.2.1 z hz.1).trans (g₂.2.2.2.1 z hz.2).symm)⟩⟩
    obtain ⟨V, τ, g, hVo, hsV, hτs, hiso, hd⟩ := hL.unif Ψ Ψ' h
    have hsrc : ∀ q ∈ V, (t4gGerm h V τ hiso q).src = q := fun q hq => by
      simp only [t4gGerm, dif_pos hq]
      rfl
    have htgt : EqOn τ (fun q => (t4gGerm h V τ hiso q).tgt) V := fun q hq => by
      simp only [t4gGerm, dif_pos hq]
      rfl
    refine ⟨V, t4gGerm h V τ hiso, hVo, hsV, t4g_trans_eq_of_src (hsrc _ hsV), hsrc, ⟨g, ?_⟩, hVo⟩
    rw [← htgt.image_eq]
    exact hd.congr_left htgt

/-- **Memoir Theorem 3.13.** -/
theorem p1hm_theorem_3_13 (hG : ∀ i, Subsingleton (Φ i).G) (hL : P1hmLoc Φ) :
    Theorem_3_13 (p1hmUC Φ) (p1hmCS Φ) := (p1hm_theorem_3_13_iff hG).2 hL

/-! ## 3. Point-finiteness and faithfulness -/

variable (Φ) in
/-- **Every point of `Z` lies in finitely many charts.** -/
def P1hmPF : Prop := ∀ z, {i | z ∈ range (p1hmπ Φ i)}.Finite

/-- **The family is point-finite** if every point of `Z` lies in finitely many charts. -/
theorem p1hm_pointFinite (hf : P1hmPF Φ) : PointFinite (p1hmUC Φ) := fun Ψ o => by
  let S : Set κ := {i | (t4gCat Ob haut).π (Ψ.1.obj o) ∈ range (p1hmπ Φ i)}
  have hS : S.Finite := hf _
  refine (hS.image Φ).preimage Subtype.val_injective.injOn |>.subset ?_
  rintro Ψ' ⟨e, he⟩
  obtain ⟨i, h⟩ := p1hmUC_unif Ψ'
  obtain ⟨Ψ', hm⟩ := Ψ'
  change Ψ' = Φ i at h
  subst h
  refine ⟨i, ⟨e.tgt, ?_⟩, rfl⟩
  obtain ⟨f⟩ := t4g_iso_of_trans e
  rw [← he]
  exact p1hm_π_iff.2 ⟨f.symm⟩

theorem p1hmPF_of_finite [Finite κ] : P1hmPF Φ := fun _ => Set.toFinite _

theorem p1hm_tangentFaithful (hG : ∀ i, Subsingleton (Φ i).G) :
    ∀ (α : (t4gCat Ob haut).Obj), ∀ Ψ ∈ (p1hmUC Φ).F α,
      ∀ y : Ψ.P.SmoothLevel, IsTangentFaithfulAt Ψ y := by
  rintro α Ψ ⟨i, rfl, -⟩ y g _ _
  have := hG i
  exact Subsingleton.elim (α := (Φ i).G) _ _

theorem p1hm_locallyFaithful (hG : ∀ i, Subsingleton (Φ i).G) :
    ∀ (α : (t4gCat Ob haut).Obj), ∀ Ψ ∈ (p1hmUC Φ).F α, IsLocallyFaithful Ψ := by
  rintro α Ψ ⟨i, rfl, -⟩ g _ _
  have := hG i
  exact Subsingleton.elim (α := (Φ i).G) _ _

/-! ## 4. Transition data on the whole overlaps -/

section TD

variable {A B : (t4gCat Ob haut).Uniformizer}

/-- The overlap of two charts, in the first one. -/
def p1hmDom (A B : (t4gCat Ob haut).Uniformizer) : Set A.O := {q | ∃ e : A.Trans B, e.src = q}

open scoped Classical in
/-- The element of `M(A, B)` with source `q`; off the overlap it is `h`. -/
def p1hmMap (h : A.Trans B) (q : A.O) : A.Trans B :=
  if hq : q ∈ p1hmDom A B then hq.choose else h

lemma p1hmMap_src (h : A.Trans B) {q : A.O} (hq : q ∈ p1hmDom A B) : (p1hmMap h q).src = q := by
  rw [p1hmMap, dif_pos hq]
  exact hq.choose_spec

lemma p1hmMap_eq [Subsingleton B.G] (h e : A.Trans B) {q : A.O} (he : e.src = q) :
    p1hmMap h q = e :=
  t4g_trans_eq_of_src ((p1hmMap_src h ⟨e, he⟩).trans he.symm)

lemma p1hm_isOpen_dom (hL : T4gLocalTrans Ob haut A B) : IsOpen (p1hmDom A B) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨e, rfl⟩
  obtain ⟨V, τ, g, hV, heV, -, hi, -⟩ := hL e
  exact ⟨V, fun q hq => ⟨t4gTr q (τ q) (hi q hq).some, rfl⟩, hV, heV⟩

/-- **The transition map of two charts is an sc-diffeomorphism between the overlaps.** -/
theorem p1hm_scDiffeo [Subsingleton A.G] [Subsingleton B.G] (hL : T4gLocalTrans Ob haut A B)
    (h : A.Trans B) : A.P.IsScDiffeoOn B.P (fun q => (p1hmMap h q).tgt)
      (fun q => (p1hmMap h.inv q).tgt) (p1hmDom A B) (p1hmDom B A) := by
  have hinj : ∀ (e : A.Trans B), (p1hmMap h e.src).tgt = e.tgt := fun e => by
    rw [p1hmMap_eq h e rfl]
  have hinj' : ∀ (e : A.Trans B), (p1hmMap h.inv e.tgt).tgt = e.src := fun e => by
    have h1 : p1hmMap h.inv e.tgt = e.inv := p1hmMap_eq h.inv e.inv rfl
    rw [h1]
    rfl
  have hmem : ∀ e : A.Trans B, e.tgt ∈ p1hmDom B A := fun e => ⟨e.inv, rfl⟩
  have hO' : ∀ q ∈ p1hmDom B A, ∃ e : A.Trans B, e.tgt = q := by
    rintro _ ⟨e, rfl⟩
    exact ⟨e.inv, rfl⟩
  have key : ∀ e : A.Trans B, ∃ V : Set A.O, IsOpen V ∧ e.src ∈ V ∧ V ⊆ p1hmDom A B ∧
      (fun q => (p1hmMap h q).tgt) '' V ⊆ p1hmDom B A ∧
      A.P.IsScDiffeoOn B.P (fun q => (p1hmMap h q).tgt) (fun q => (p1hmMap h.inv q).tgt) V
        ((fun q => (p1hmMap h q).tgt) '' V) := by
    intro e
    obtain ⟨V, τ, g, hV, heV, -, hi, hd⟩ := hL e
    let ee : ∀ q ∈ V, A.Trans B := fun q hq => t4gTr q (τ q) (hi q hq).some
    have h1 : EqOn τ (fun q => (p1hmMap h q).tgt) V := fun q hq => (hinj (ee q hq)).symm
    have h2 : EqOn g (fun q => (p1hmMap h.inv q).tgt) (τ '' V) := by
      rintro _ ⟨q, hq, rfl⟩
      rw [hd.left_inv q hq]
      exact (hinj' (ee q hq)).symm
    refine ⟨V, hV, heV, fun q hq => ⟨ee q hq, rfl⟩, ?_, ?_⟩
    · rw [← h1.image_eq]
      rintro _ ⟨q, hq, rfl⟩
      exact hmem (ee q hq)
    · rw [← h1.image_eq]
      exact ((hd.congr_left h1).symm.congr_left h2).symm
  refine ⟨MPolyfold.IsScSmoothOn.of_locally (p1hm_isOpen_dom hL) ?_,
    MPolyfold.IsScSmoothOn.of_locally ?_ ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨e, rfl⟩
    obtain ⟨V, hV, heV, hsub, -, hd⟩ := key e
    exact ⟨V, hV, heV, hsub, hd.isScSmoothOn⟩
  · refine isOpen_iff_forall_mem_open.2 fun q hq => ?_
    obtain ⟨e, rfl⟩ := hO' q hq
    obtain ⟨V, hV, heV, hsub, hsub', hd⟩ := key e
    exact ⟨_, hsub', hd.isOpen_target, e.src, heV, hinj e⟩
  · intro q hq
    obtain ⟨e, rfl⟩ := hO' q hq
    obtain ⟨V, hV, heV, hsub, hsub', hd⟩ := key e
    exact ⟨_, hd.isOpen_target, ⟨e.src, heV, hinj e⟩, hsub', hd.isScSmoothOn_inv⟩
  · rintro _ ⟨e, rfl⟩
    change (p1hmMap h e.src).tgt ∈ _
    rw [hinj]
    exact hmem e
  · intro q hq
    obtain ⟨e, rfl⟩ := hO' q hq
    change (p1hmMap h.inv e.tgt).tgt ∈ _
    rw [hinj']
    exact ⟨e, rfl⟩
  · rintro _ ⟨e, rfl⟩
    rw [hinj, hinj']
  · intro q hq
    obtain ⟨e, rfl⟩ := hO' q hq
    rw [hinj', hinj]

end TD

/-- **Transition data without a finiteness condition**: the transition from `Ψ` to `Ψ'` is defined
on the whole overlap. -/
def p1hmTD (hG : ∀ i, Subsingleton (Φ i).G) (hL : P1hmLoc Φ) : (p1hmUC Φ).TransitionData where
  dom Ψ Ψ' _ := p1hmDom Ψ.1 Ψ'.1
  map _ _ h := p1hmMap h
  isOpen_dom Ψ Ψ' _ := p1hm_isOpen_dom (hL.unif Ψ Ψ')
  mem_dom _ _ h := ⟨h, rfl⟩
  map_src Ψ Ψ' h := by
    have := p1hmUC_subsingleton hG Ψ'
    exact p1hmMap_eq h h rfl
  src_map _ _ h q hq := p1hmMap_src h hq
  diffeo Ψ Ψ' h := by
    have := p1hmUC_subsingleton hG Ψ
    have := p1hmUC_subsingleton hG Ψ'
    have hd := p1hm_scDiffeo (hL.unif Ψ Ψ') h
    exact ⟨_, hd.image_eq.symm ▸ hd⟩
  map_hat Ψ p q _ := by
    have := p1hmUC_subsingleton hG Ψ
    exact p1hmMap_eq _ _ rfl
  stability Ψ Ψ' h q _ p hp := by
    have := p1hmUC_subsingleton hG Ψ'
    exact p1hmMap_eq _ _ (p1hmMap_src h hp.2)
  identity Ψ o q _ := by
    have := p1hmUC_subsingleton hG Ψ
    exact p1hmMap_eq _ _ rfl
  inversion Ψ Ψ' h q _ _ := by
    have := p1hmUC_subsingleton hG Ψ
    exact p1hmMap_eq _ _ rfl
  multiplication Ψ Ψ' Ψ'' h h' hh q hq hq' _ := by
    have := p1hmUC_subsingleton hG Ψ''
    refine (p1hmMap_eq _ _ ?_).symm
    exact p1hmMap_src h hq
  hausdorff Ψ Ψ' h₁ h₂ hne hs := by
    have := p1hmUC_subsingleton hG Ψ'
    exact absurd (t4g_trans_eq_of_src hs) hne

/-! ## 5. The natural topology -/

section Top

variable (hcov : P1hmCov Φ)

include hcov

/-- The collection of memoir Definition 3.26 is the topology `p1hmTop`. -/
theorem p1hm_natOpen_iff (hL : P1hmLoc Φ) {W : Set (t4gCat Ob haut).OrbitSpace} :
    (p1hmUC Φ).NatOpen W ↔ IsOpen[p1hmTop Φ] W := by
  constructor
  · intro h
    let _ := p1hmTop Φ
    refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
    obtain ⟨_, rfl, _, ⟨i, rfl, -⟩, q, rfl, V, hV, hqV, hsub⟩ := h z hz
    exact ⟨_, hsub, p1hmπ_isOpenMap hL i V hV, q, hqV, rfl⟩
  · intro h z hz
    obtain ⟨i, q, rfl⟩ := hcov.surj z
    refine ⟨_, rfl, Φ i, ⟨i, rfl, q, rfl⟩, q, rfl, _, p1hm_isOpen_iff.1 h i, hz, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hx

/-- **For every transition data the natural topology is `p1hmTop Φ`.** -/
theorem p1hm_natTop (hL : P1hmLoc Φ) (T : (p1hmUC Φ).TransitionData)
    (hB : (p1hmUC Φ).HasClassUniformizers) : (basicOf _ T).natTop hB = p1hmTop Φ :=
  TopologicalSpace.ext (funext fun _ => propext (p1hm_natOpen_iff hcov hL))

end Top

/-! ## 6. Theorem 3.22 and the polyfold structure -/

section Main

variable (hG : ∀ i, Subsingleton (Φ i).G) (hL : P1hmLoc Φ)
  (hSC : ∀ i, SecondCountableTopology (Φ i).O) (hct : P1hmCount Φ)

include hG hL hSC in
/-- **Memoir Theorem 1.6, second countability**, for every transition data. -/
theorem p1hm_theorem_1_6_sc (T : (p1hmUC Φ).TransitionData) :
    Theorem_1_6_sc (p1hmUC Φ) T (p1hmHB hct.cov) := by
  unfold Theorem_1_6_sc
  rw [p1hm_natTop hct.cov hL]
  exact p1hm_secondCountable hG hL hSC hct

include hG hL in
/-- **Theorem 3.22 is the metrizability of `Z`**, for second countable `Z`. -/
theorem p1hm_theorem_3_22_of_metrizable (hcov : P1hmCov Φ) (hm : @MetrizableSpace _ (p1hmTop Φ))
    (T : (p1hmUC Φ).TransitionData) : Theorem_3_22 (p1hmUC Φ) T := by
  have hm' : @MetrizableSpace _ ((basicOf _ T).natTop (p1hmHB hcov)) := by
    rw [p1hm_natTop hcov hL]
    exact hm
  exact ((basicOf _ T).proposition_19_4_2_one_iff_two (p1hmHB hcov)).2
    (((basicOf _ T).proposition_19_4_7 (p1hmHB hcov)).1 hm').1

include hG hL hSC hct in
/-- **Memoir Theorem 3.22** for every transition data, from the closure condition with one
neighbourhood for all targets. -/
theorem p1hm_theorem_3_22 (hcl : P1hmClosed Φ) (T : (p1hmUC Φ).TransitionData) :
    Theorem_3_22 (p1hmUC Φ) T :=
  p1hm_theorem_3_22_of_metrizable hG hL hct.cov (p1hm_metrizable hG hL hSC hct hcl) T

include hG hL hSC hct in
/-- **Theorem 3.22 is the closure condition** with one neighbourhood for all targets. -/
theorem p1hm_theorem_3_22_iff (T : (p1hmUC Φ).TransitionData) :
    Theorem_3_22 (p1hmUC Φ) T ↔ P1hmClosed Φ := by
  refine ⟨fun h => ?_, fun h => p1hm_theorem_3_22 hG hL hSC hct h T⟩
  have hm := metrizable_of_theorem_3_22 _ T (p1hmHB hct.cov) h
    (p1hm_theorem_1_6_sc hG hL hSC hct T)
  rw [p1hm_natTop hct.cov hL] at hm
  let _ := p1hmTop Φ
  let _ := metrizableSpaceMetric (t4gCat Ob haut).OrbitSpace
  exact (p1hm_closed_iff_regular hG hL hct.cov).2 inferInstance

include hG hL hSC in
/-- **The polyfold structure on `Z`** (memoir Theorem 1.6), for every transition data and any index
type: the natural topology is metrizable, the construction has the property (ZHOU) and is
effective, and there is a polyfold class. -/
theorem p1hm_polyfold (hcl : P1hmClosed Φ) (T : (p1hmUC Φ).TransitionData) :
    ∃ hm : @MetrizableSpace (t4gCat Ob haut).OrbitSpace
        ((basicOf _ T).natTop (p1hmHB hct.cov)),
      (basicOf _ T).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf _ T).toGCTOfMetrizable (p1hmHB hct.cov)
        hm).toGroupoidStr.OrbitSpace) := by
  have hm : @MetrizableSpace (t4gCat Ob haut).OrbitSpace
      ((basicOf _ T).natTop (p1hmHB hct.cov)) := by
    rw [p1hm_natTop hct.cov hL]
    exact p1hm_metrizable hG hL hSC hct hcl
  exact ⟨hm, polyfold_isZhou_isEffective _ (p1hmHB hct.cov) hm (p1hm_tangentFaithful hG)
    (p1hm_locallyFaithful hG)⟩

include hSC in
/-- **The polyfold structure on `Z` for a point-finite family with any index type**: the conclusion
of `t4g_polyfold_structure`. -/
theorem p1hm_polyfold_pf (hcl : P1hmClosed Φ) (hf : P1hmPF Φ) :
    ∃ (hm : @MetrizableSpace (t4gCat Ob haut).OrbitSpace
        ((basicOf (p1hmUC Φ) (gwTransitionData (p1hm_theorem_3_13 hG hL) p1hm_csClosed
          (p1hm_pointFinite hf))).natTop (p1hmHB hct.cov))),
      (basicOf (p1hmUC Φ) (gwTransitionData (p1hm_theorem_3_13 hG hL) p1hm_csClosed
        (p1hm_pointFinite hf))).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsZhou ∧
      (BasicConstruction.toPolyfoldConstruction hm).IsEffective ∧
      Nonempty (PolyfoldClass ((basicOf (p1hmUC Φ) (gwTransitionData (p1hm_theorem_3_13 hG hL)
        p1hm_csClosed (p1hm_pointFinite hf))).toGCTOfMetrizable (p1hmHB hct.cov)
          hm).toGroupoidStr.OrbitSpace) :=
  p1hm_polyfold hG hL hSC hct hcl _

end Main

end Fam

end GWMemoir
