import GWMemoir.P1Kk13

/-!
# The strong bundle over the space of all stable maps does not depend on the choices

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.10 and 1.11
(p. 9).  The strong bundle `W → Z` and its section `∂̄_J` are built from a family of charts with
bundle data and a locally finite shrinking of it.  Two such choices on the same category, whose
bundle charts are comparable (`P1zbLoc`), give the same bundle with the same section, in the
following sense (`P1kkIso`): there is a homeomorphism `Θ : W → W'` over the identity of the set of
all classes, which is the identity on the forms, carries `∂̄_J` to `∂̄_J`, and which is, near every
point and in every pair of charts, a local strong bundle isomorphism over an sc-diffeomorphism.

* `p1kkE h T i`: the chart `K_i → W` of the total space, an open embedding
  (`p1kkE_isOpenEmbedding`);
* `p1kkE_repr_iff`: `k` represents `ξ` exactly when the vector of `W` given by `k` does;
* **`P1kkIso h T h' T' Θ`**: the comparison described above;
* **`p1kk_exists_iso`**: it exists, for two families with comparable bundle charts;
* **`p1kk_W_iso`**: for any two choices of the tree charts and of the shrinkings;
* **`p1kk_W_iso_shr`**: for two shrinkings of one family;
* **`p1kk_Z_iso`**, `p1kk_Z_iso_all`, `p1kk_Z_iso_shr`: the base: the identity of the set
  of all classes is a homeomorphism of the two spaces and an sc-diffeomorphism in the charts of the
  shrunk families.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

/-! ## 1. The charts of the total space -/

section Gen

variable {d : ℝ} {C : GCT.{1}} {ι : Type} {Ψ : ι → C.LocalUniformizer}
  {F : ι → Type 1} [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  [∀ i, CompleteSpace (F i)]
  {D : ∀ i, GwIsoBunData (Ψ i).toUniformizer (F i)} {mp : C.Obj → StableMap omS2 3 3 d}
  {Rep : ∀ i (k : (D i).K), Form E2 (mp ((Ψ i).obj ((D i).p k))).dom → Prop}
  (hob : ∀ i x j y, MBRel Ψ i x j y ↔
    Nonempty ((mp ((Ψ i).obj x)).Iso (mp ((Ψ j).obj y))))
  (hgood : ∀ i, (p1zbU Ψ D (p1khOb Ψ mp) Rep i).Good)
  (hL : ∀ i j, P1zbLoc (p1zbU Ψ D (p1khOb Ψ mp) Rep i) (p1zbU Ψ D (p1khOb Ψ mp) Rep j))
  (hcov : ∀ α : C.Obj, ∃ i x, (Ψ i).obj x = α)

/-- **The vector given by `k ∈ K_i` represents `ξ` exactly when `k` does.** -/
theorem p1kk_repr_gen (i : ι) (k : (D i).K) (ξ : Form E2 (mp ((Ψ i).obj ((D i).p k))).dom) :
    P1khRepAt hob hgood hL hcov ((Ψ i).obj ((D i).p k))
      (mbObj hcov (p1zbT (Ψ := Ψ) (D := D) (ob := p1khOb Ψ mp) (Rep := Rep) hob hgood hL) i k).2 ξ ↔
      Rep i k ξ := by
  have e := (mbVal_mbObj' hcov (p1zbT (Ψ := Ψ) (D := D) (ob := p1khOb Ψ mp) (Rep := Rep)
    hob hgood hL) (i := i) (k := k) rfl i _ rfl).trans (MBCocycle.T_self _ _ _ _)
  have key : p1khR Ψ D mp Rep i ((D i).p k) ((D i).fiber _ ⟨k, rfl⟩) ξ ↔ Rep i k ξ := by
    unfold p1khR
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact p1hpRep_iff (hgood i) k ξ
  constructor
  · intro hv
    have h1 := P1khRepAt.all hob hgood hL hcov hv i _ (StableMap.Iso.refl _)
    rw [p1hp_refl_pull] at h1
    exact key.1 (e ▸ h1)
  · intro hv
    refine ⟨i, _, StableMap.Iso.refl _, ?_⟩
    rw [p1hp_refl_pull]
    exact e.symm ▸ key.2 hv

end Gen

section One

variable {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)

/-- **The topology of `W`**, the finest one for which the charts `K_i → W` are continuous. -/
@[reducible] def p1kkTopW : TopologicalSpace (P1khTot h T) :=
  mbTopE (p1kh_hcov h T) (p1khGl h T)

/-- **`p1kkTopW` is the topology of the total space of the strong bundle `p1hmZW h T`.** -/
theorem p1kkTopW_bundle : ∃ (t' : TopologicalSpace
    (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).OrbitSpace)
    (W : @StrongPolyfoldBundle (P1khTot h T) _ (p1kkTopW h T) t' (p1khProj h T)),
    HEq W (p1hmZW h T) := by
  refine ⟨?_, ?_, ?_⟩
  rotate_left
  · exact p1hmZW h T
  · exact HEq.rfl

/-- **The chart `K_i → W`** of the total space of `W → Z`. -/
abbrev p1kkE (i : T.Idx) (k : (p1hmZA h T i).toB.K) : P1khTot h T :=
  mbE (p1kh_hcov h T) (p1khGl h T) i k

/-- The object of the shrunk chart `i` at `x`. -/
abbrev p1kkOb (i : T.Idx) (x : (p1hmZA h T i).toB.O) : P1khObj h T := (p1khLU h T i).obj x

/-- The vector of the fibre of `W` given by `k ∈ K_i`. -/
abbrev p1kkV (i : T.Idx) (k : (p1hmZA h T i).toB.K) :
    p1khV h T (p1kkOb h T i ((p1hmZA h T i).toB.p k)) :=
  (mbObj (p1kh_hcov h T) (p1khGl h T) i k).2

theorem p1kkE_eq (i : T.Idx) (k : (p1hmZA h T i).toB.K) :
    p1kkE h T i k = p1khTotPt h T (p1kkOb h T i ((p1hmZA h T i).toB.p k)) (p1kkV h T i k) := rfl

/-- **`k` represents `ξ` exactly when the vector of `W` given by `k` represents `ξ`.** -/
theorem p1kkE_repr_iff (i : T.Idx) (k : (p1hmZA h T i).toB.K)
    (ξ : Form E2 ((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p k)).dom) :
    P1khRepr h T (p1kkOb h T i ((p1hmZA h T i).toB.p k)) (p1kkV h T i k) ξ ↔
      (p1hmZA h T i).toB.Rep k ξ :=
  p1kk_repr_gen (Ψ := p1khLU h T) (D := fun i => (p1hmZA h T i).D) (mp := fun α => α.1)
    (Rep := fun i => (p1hmZA h T i).Rep) (p1kh_hob h T) (fun i => (p1hmZA_ok h T i).good)
    (p1hmZA_loc h T) (p1kh_hcov h T) i k ξ

/-- Every chart `K_i → W` is continuous. -/
theorem p1kkE_continuous (i : T.Idx) : @Continuous _ _ _ (p1kkTopW h T) (p1kkE h T i) :=
  mb_continuous_E (p1kh_hcov h T) (p1khGl h T) i

/-- **The charts `K_i → W` are open embeddings.** -/
theorem p1kkE_isOpenEmbedding (i : T.Idx) :
    @Topology.IsOpenEmbedding _ _ _ (p1kkTopW h T) (p1kkE h T i) :=
  mb_isOpenEmbedding_E (p1kh_hcov h T) (p1khGl h T)
    (fun i => T.hG' h.hG i) _ _
    (p1hmGl_spec (p1hmZ_ne h T) (p1hmEP_hB _) (p1hmZ_313 h T)
      (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _) (p1hmZA_ok h T)
      (p1hmZA_loc h T)).1 i

/-- The value of the section `∂̄_J` in the chart `i`, as a point of `K_i`. -/
def p1kkSec (i : T.Idx) (x : (p1hmZA h T i).toB.O) : (p1hmZA h T i).toB.K :=
  (((p1hmZA h T i).D.fiber x).symm ((p1hmZA h T i).g x)).1

theorem p1kkSec_p (i : T.Idx) (x : (p1hmZA h T i).toB.O) :
    (p1hmZA h T i).toB.p (p1kkSec h T i x) = x :=
  (((p1hmZA h T i).D.fiber x).symm ((p1hmZA h T i).g x)).2

/-- It represents `∂̄_J u`. -/
theorem p1kkSec_rep (i : T.Idx) (x : (p1hmZA h T i).toB.O) :
    (p1hmZA h T i).toB.Rep (p1kkSec h T i x)
      (((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p (p1kkSec h T i x))).dbar jStd) :=
  (p1hmZA_ok h T i).rep x

end One

/-! ## 2. The comparison of two bundles -/

section Two

variable {d : ℝ} {ι κ κ' : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)
  {Φ' : κ' → (t4gCat Ob haut).Uniformizer} {A' : ∀ i, P1hmBd (Φ' i)} {n' : ℕ}
  (h' : P1hmZH Φ' A' n') (T' : P1hmShr Φ')

/-- **`Θ` identifies the bundles `W → Z` and `W' → Z` with their sections.**

* `cover`: `Θ` covers the identity of the set of all classes of stable maps;
* `homeo`: `Θ` is a homeomorphism of the total spaces;
* `form`: `Θ` is the identity on the forms: it carries the point of `v ∈ W_α` to the point of
  `w ∈ W'_β` if `v` represents `ξ` and `w` represents `ξ ∘ Tf⁻¹`, for an isomorphism `f : α ≅ β`;
* `sec`: `Θ` carries the values of `∂̄_J` to the values of `∂̄_J`;
* `loc`: `Θ` is a strong bundle isomorphism in the charts: if the stable maps at `x` in the chart
  `i` of `W` and at `y` in the chart `j` of `W'` are isomorphic, there is a local strong bundle
  isomorphism `Λ` between the chart bundles, over an sc-diffeomorphism of an open neighbourhood of
  `x` which carries `x` to `y` and every point to a point with an isomorphic stable map, such that
  `Θ` is `Λ` in the charts and `Λ` carries the section `∂̄_J` in the chart `i` to the one in the
  chart `j`. -/
structure P1kkIso (Θ : P1khTot h T ≃ P1khTot h' T') : Prop where
  cover : ∀ z, p1khJ h' T' (p1khProj h' T' (Θ z)) = p1khJ h T (p1khProj h T z)
  homeo : @IsHomeomorph _ _ (p1kkTopW h T) (p1kkTopW h' T') Θ
  form : ∀ α β (f : α.1.Iso β.1) v w (ξ : p1wiFib α.1), P1khRepr h T α v ξ.1 →
    P1khRepr h' T' β w (f.symm.φ.pullbackForm ξ.1) →
      Θ (p1khTotPt h T α v) = p1khTotPt h' T' β w
  sec : ∀ (k₁ k₂ : ℕ) (δ₁ δ₂ : ℝ) α β, Nonempty (α.1.Iso β.1) →
    Θ (p1khTotPt h T α (p1khDbar h T k₁ δ₁ α)) = p1khTotPt h' T' β (p1khDbar h' T' k₂ δ₂ β)
  loc : ∀ i j x y, Nonempty (((p1hmZA h T i).toB.ob x).Iso ((p1hmZA h' T' j).toB.ob y)) →
    ∃ (V : Set (p1hmZA h T i).toB.O) (V' : Set (p1hmZA h' T' j).toB.O)
      (Λ : StrongBundle.LocalIso (p1hmZA h T i).toB.B (p1hmZA h' T' j).toB.B V V'),
      x ∈ V ∧ Λ.ϕ x = y ∧ P1hpCmp Λ ∧
      (∀ k, (p1hmZA h T i).toB.p k ∈ V → Θ (p1kkE h T i k) = p1kkE h' T' j (Λ.Φ k)) ∧
      ∀ a ∈ V, Λ.Φ (p1kkSec h T i a) = p1kkSec h' T' j (Λ.ϕ a)

variable {h T h' T'}

/-- The comparison of the charts passes to the shrunk charts. -/
theorem p1kk_shr_loc (hL : ∀ i j, P1zbLoc (A i).toB (A' j).toB) (i : T.Idx) (j : T'.Idx) :
    P1zbLoc (p1hmZA h T i).toB (p1hmZA h' T' j).toB :=
  p1hmBR_loc (A := (A i.1).toB) (B := (A' j.1).toB) (T.V i.1) (T.isOpen i.1) (T'.V j.1)
    (T'.isOpen j.1) (h.ok i.1).good (h'.ok j.1).good (hL i.1 j.1)

/-- A comparison of two charts carries the section `∂̄_J` to the section `∂̄_J`. -/
theorem p1kk_cmp_sec {i : T.Idx} {j : T'.Idx} {V : Set (p1hmZA h T i).toB.O}
    {V' : Set (p1hmZA h' T' j).toB.O}
    {Λ : StrongBundle.LocalIso (p1hmZA h T i).toB.B (p1hmZA h' T' j).toB.B V V'}
    (hΛ : P1hpCmp Λ) {a : (p1hmZA h T i).toB.O} (ha : a ∈ V) :
    Λ.Φ (p1kkSec h T i a) = p1kkSec h' T' j (Λ.ϕ a) := by
  have hp := p1kkSec_p h T i a
  have hk : (p1hmZA h T i).toB.p (p1kkSec h T i a) ∈ V := by rw [hp]; exact ha
  have hc : (p1hmZA h' T' j).toB.p (Λ.Φ (p1kkSec h T i a)) = Λ.ϕ a :=
    (Λ.covers _ hk).trans (congrArg _ hp)
  obtain ⟨f⟩ : Nonempty (((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p (p1kkSec h T i a))).Iso
      ((p1hmZA h' T' j).toB.ob ((p1hmZA h' T' j).toB.p (Λ.Φ (p1kkSec h T i a))))) := by
    rw [hc, hp]; exact hΛ.iso ha
  have h1 := hΛ.rep _ hk f _ (p1kkSec_rep h T i a)
  rw [f.symm.pullbackForm_dbar jStd] at h1
  have hc' := hc.trans (p1kkSec_p h' T' j (Λ.ϕ a)).symm
  obtain ⟨g⟩ : Nonempty (((p1hmZA h' T' j).toB.ob ((p1hmZA h' T' j).toB.p
      (Λ.Φ (p1kkSec h T i a)))).Iso ((p1hmZA h' T' j).toB.ob
        ((p1hmZA h' T' j).toB.p (p1kkSec h' T' j (Λ.ϕ a))))) := by
    rw [hc']; exact ⟨StableMap.Iso.refl _⟩
  refine (p1hmZA_ok h' T' j).good.uniq _ _ hc' g _ h1 ?_
  rw [g.symm.pullbackForm_dbar jStd]
  exact p1kkSec_rep h' T' j (Λ.ϕ a)

/-- A bijection which is the identity on the forms is the comparison `Λ` in the charts. -/
theorem p1kk_cmp_E (H : ∀ i, P1khCls (A i).toB) {Θ : P1khTot h T ≃ P1khTot h' T'}
    (hΘ : ∀ α β (f : α.1.Iso β.1) v w (ξ : p1wiFib α.1), P1khRepr h T α v ξ.1 →
      P1khRepr h' T' β w (f.symm.φ.pullbackForm ξ.1) →
        Θ (p1khTotPt h T α v) = p1khTotPt h' T' β w)
    {i : T.Idx} {j : T'.Idx} {V : Set (p1hmZA h T i).toB.O} {V' : Set (p1hmZA h' T' j).toB.O}
    {Λ : StrongBundle.LocalIso (p1hmZA h T i).toB.B (p1hmZA h' T' j).toB.B V V'}
    (hΛ : P1hpCmp Λ) {k : (p1hmZA h T i).toB.K} (hk : (p1hmZA h T i).toB.p k ∈ V) :
    Θ (p1kkE h T i k) = p1kkE h' T' j (Λ.Φ k) := by
  obtain ⟨-, φ, -, h1, -⟩ := p1kh_memoir h H T 0 0
  have hr := (h1 (p1kkOb h T i ((p1hmZA h T i).toB.p k)) (p1kkV h T i k) _).2 rfl
  have hr' := (p1kkE_repr_iff h T i k _).1 hr
  obtain ⟨f⟩ : Nonempty (((p1hmZA h T i).toB.ob ((p1hmZA h T i).toB.p k)).Iso
      ((p1hmZA h' T' j).toB.ob ((p1hmZA h' T' j).toB.p (Λ.Φ k)))) := by
    rw [Λ.covers _ hk]; exact hΛ.iso hk
  exact hΘ _ _ f _ _ _ hr ((p1kkE_repr_iff h' T' j (Λ.Φ k) _).2 (hΛ.rep k hk f _ hr'))

/-- A bijection which is the identity on the forms is continuous. -/
theorem p1kk_continuous (H : ∀ i, P1khCls (A i).toB) (hL : ∀ i j, P1zbLoc (A i).toB (A' j).toB)
    {Θ : P1khTot h T ≃ P1khTot h' T'}
    (hΘ : ∀ α β (f : α.1.Iso β.1) v w (ξ : p1wiFib α.1), P1khRepr h T α v ξ.1 →
      P1khRepr h' T' β w (f.symm.φ.pullbackForm ξ.1) →
        Θ (p1khTotPt h T α v) = p1khTotPt h' T' β w) :
    @Continuous _ _ (p1kkTopW h T) (p1kkTopW h' T') Θ := by
  let _ := p1kkTopW h' T'
  refine continuous_iSup_dom.2 fun i => continuous_coinduced_dom.2
    (continuous_iff_continuousAt.2 fun k => ?_)
  obtain ⟨j, y, g⟩ := T'.cov h'.hG (p1khIn h T (p1kkOb h T i ((p1hmZA h T i).toB.p k)))
  obtain ⟨V, V', Λ, hx, -, hΛ⟩ := (p1kk_shr_loc (h := h) (h' := h') hL i j _ y g).exists_cmp
  have ho : IsOpen ((p1hmZA h T i).toB.p ⁻¹' V) :=
    Λ.isOpen_U.preimage (p1hmZA h T i).toB.B.continuous
  have hc : ContinuousAt (fun k => p1kkE h' T' j (Λ.Φ k)) k :=
    (p1kkE_continuous h' T' j).continuousAt.comp
      (Λ.zero.isScSmoothOn.continuousOn.continuousAt (ho.mem_nhds hx))
  exact hc.congr (Filter.eventuallyEq_of_mem (ho.mem_nhds hx) fun k' hk' =>
    (p1kk_cmp_E H hΘ hΛ hk').symm)

variable (h T h' T') in
/-- **Two families of charts with comparable bundle charts give the same strong bundle with the same
section**, for all locally finite shrinkings. -/
theorem p1kk_exists_iso (H : ∀ i, P1khCls (A i).toB) (H' : ∀ i, P1khCls (A' i).toB)
    (hL : ∀ i j, P1zbLoc (A i).toB (A' j).toB) :
    ∃ Θ : P1khTot h T ≃ P1khTot h' T', P1kkIso h T h' T' Θ := by
  obtain ⟨Θ, h1, h2, -⟩ := p1kh_W_indep h T H h' T' H' 0 0 0 0
  refine ⟨Θ, h1, ?_, h2, fun k₁ k₂ δ₁ δ₂ α β ⟨f⟩ => ?_, fun i j x y g => ?_⟩
  · let _ := p1kkTopW h T
    let _ := p1kkTopW h' T'
    exact (Homeomorph.mk Θ (p1kk_continuous H hL h2) (p1kk_continuous (Θ := Θ.symm) H'
      (fun j i => (hL i j).symm) fun β α f w v ζ hw hv => by
        rw [Equiv.symm_apply_eq]
        refine (h2 α β f.symm v w ⟨_, p1kh_pull_mem f ζ.2⟩ hv ?_).symm
        have e : f.symm.symm.φ.pullbackForm (f.symm.φ.pullbackForm ζ.1) = ζ.1 :=
          pullbackForm_symm_trans f.symm ζ.1
        rw [e]
        exact hw)).isHomeomorph
  · obtain ⟨-, φ, -, a1, -, -, -, a5⟩ := p1kh_memoir h H T k₁ δ₁
    obtain ⟨-, φ', -, b1, -, -, -, b5⟩ := p1kh_memoir h' H' T' k₂ δ₂
    refine h2 α β f _ _ (φ α (p1khDbar h T k₁ δ₁ α)) ((a1 _ _ _).2 rfl) ?_
    have e : f.symm.φ.pullbackForm (φ α (p1khDbar h T k₁ δ₁ α)).1 =
        (φ' β (p1khDbar h' T' k₂ δ₂ β)).1 := by rw [a5, b5, p1wi_off_iso f]
    rw [e]
    exact (b1 _ _ _).2 rfl
  · obtain ⟨V, V', Λ, hx, hy, hΛ⟩ := (p1kk_shr_loc (h := h) (h' := h') hL i j x y g).exists_cmp
    exact ⟨V, V', Λ, hx, hy, hΛ, fun k hk => p1kk_cmp_E H h2 hΛ hk,
      fun a ha => p1kk_cmp_sec hΛ ha⟩

end Two

/-! ## 3. The space of all stable maps -/

/-- **The strong bundle `W → Z` and its section `∂̄_J` do not depend on the choices**: for all
choices `B`, `B'` of the tree charts, all conditions `Q`, `Q'` on the radii which contain the
bounds, and all locally finite shrinkings `T`, `T'`, there is a homeomorphism `Θ : W → W'` over the
identity of the set of all classes, which is the identity on the forms, carries `∂̄_J` to `∂̄_J`,
and is a local strong bundle isomorphism over sc-diffeomorphisms in the charts. -/
theorem p1kk_W_iso {B B' : P1hiBase} {Q : P1hiExt B} {Q' : P1hiExt B'} (hQ : P1kdEx Q)
    (hQ' : P1kdEx Q') (T : P1hmShr (p1hiFam (B := B) (Q := Q)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := Q'))) :
    ∃ Θ : P1khTot (p1kk_input_of hQ).zh T ≃ P1khTot (p1kk_input_of hQ').zh T',
      P1kkIso (p1kk_input_of hQ).zh T (p1kk_input_of hQ').zh T' Θ :=
  p1kk_exists_iso _ T _ T' p1khBd_cls p1khBd_cls (p1kk_bd_loc hQ hQ')

/-- **The case of the bounds `p1kdAll`**, for all choices of the tree charts and the shrinkings. -/
theorem p1kk_W_iso_all (B B' : P1hiBase) (T : P1hmShr (p1hiFam (B := B) (Q := p1kdAll B)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := p1kdAll B'))) :
    ∃ Θ : P1khTot (p1kk_input B).zh T ≃ P1khTot (p1kk_input B').zh T',
      P1kkIso (p1kk_input B).zh T (p1kk_input B').zh T' Θ :=
  p1kk_W_iso (p1kdEx_all B) (p1kdEx_all B') T T'

/-- **The bundle and the section do not depend on the shrinking**, for every family of charts with
bundle data. -/
theorem p1kk_W_iso_shr {d : ℝ} {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 d)}
    {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
    {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ} (h : P1hmZH Φ A n)
    (H : ∀ i, P1khCls (A i).toB) (T T' : P1hmShr Φ) :
    ∃ Θ : P1khTot h T ≃ P1khTot h T', P1kkIso h T h T' Θ :=
  p1kk_exists_iso h T h T' H H h.hAL

/-! ## 4. The base -/

section Base

variable {κ κ' : Type} {Φ : κ → p1hmZCat.Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
  (h : P1hmZH Φ A n) (T : P1hmShr Φ)
  {Φ' : κ' → p1hmZCat.Uniformizer} {A' : ∀ i, P1hmBd (Φ' i)} {n' : ℕ}
  (h' : P1hmZH Φ' A' n') (T' : P1hmShr Φ')

/-- Comparable bundle charts have the local transition property. -/
theorem p1kk_trans_of_loc (hL : ∀ i j, P1zbLoc (A i).toB (A' j).toB) (i : κ) (j : κ') :
    T4gLocalTrans p1hmZOb p1hmZ_haut (Φ i) (Φ' j) := p1hm_localTrans_iff.2 fun q q' e => by
  obtain ⟨V, τ, g, h1, h2, h3, h4, h5⟩ := (hL i j q q' e).base
  exact ⟨V, τ, g, h1, h2, h3, h4, h5⟩

/-- **The identity of the set of all classes identifies the polyfolds `Z` of two shrunk families.**
It gives a bijection `θ` of the orbit spaces of the two shrunk families, which is a homeomorphism
for the natural topologies of all transition data, and in every pair of charts it is an
sc-diffeomorphism between open neighbourhoods of points with isomorphic stable maps. -/
def P1kkZIso : Prop :=
  ∃ θ : (t4gCat (p1hmObR (T.fam h.hG)) (p1hmObR_haut (T.fam h.hG))).OrbitSpace ≃
      (t4gCat (p1hmObR (T'.fam h'.hG)) (p1hmObR_haut (T'.fam h'.hG))).OrbitSpace,
    (∀ z, p1khJ h' T' (θ z) = p1khJ h T z) ∧
    (∀ TD TD', @IsHomeomorph _ _
      ((basicOf (t4gUC _ (p1hmObR_haut (T.fam h.hG)) (p1hmObR_fin _) (p1hmEx _)) TD).natTop
        (p1hmEP_hB _))
      ((basicOf (t4gUC _ (p1hmObR_haut (T'.fam h'.hG)) (p1hmObR_fin _) (p1hmEx _)) TD').natTop
        (p1hmEP_hB _)) θ) ∧
    ∀ i j x y, Nonempty (((p1hmZA h T i).toB.ob x).Iso ((p1hmZA h' T' j).toB.ob y)) →
      ∃ (V : Set (p1hmZA h T i).toB.O) (τ : (p1hmZA h T i).toB.O → (p1hmZA h' T' j).toB.O)
        (g : (p1hmZA h' T' j).toB.O → (p1hmZA h T i).toB.O), IsOpen V ∧ x ∈ V ∧ τ x = y ∧
        (p1hmZA h T i).toB.P.IsScDiffeoOn (p1hmZA h' T' j).toB.P τ g V (τ '' V) ∧
        ∀ a ∈ V, θ (p1khZPt h T (p1kkOb h T i a)) = p1khZPt h' T' (p1kkOb h' T' j (τ a))

/-- **The polyfold `Z` over the shrunk charts does not depend on the family and the shrinking**, for
two families with comparable bundle charts. -/
theorem p1kk_Z_iso (hL : ∀ i j, P1zbLoc (A i).toB (A' j).toB) : P1kkZIso h T h' T' := by
  have e : p1hmTop Φ = p1hmTop Φ' := p1hmTop_eq h.hct.cov h'.hct.cov (p1kk_trans_of_loc hL)
    (p1kk_trans_of_loc fun j i => (hL i j).symm)
  have k := (p1kh_space h T).2.2
  have k' := (p1kh_space h' T').2.2
  obtain ⟨TD₀⟩ : Nonempty (t4gUC _ (p1hmObR_haut (T.fam h.hG)) (p1hmObR_fin _)
    (p1hmEx _)).TransitionData := ⟨gwTransitionData (p1hmZ_313 h T) t4g_csClosed
      (p1hmEP_pointFinite (T.pf h.hG))⟩
  obtain ⟨TD₀'⟩ : Nonempty (t4gUC _ (p1hmObR_haut (T'.fam h'.hG)) (p1hmObR_fin _)
    (p1hmEx _)).TransitionData := ⟨gwTransitionData (p1hmZ_313 h' T') t4g_csClosed
      (p1hmEP_pointFinite (T'.pf h'.hG))⟩
  have hb := @IsHomeomorph.bijective _ _ (_) (_) _ (k TD₀)
  have hb' := @IsHomeomorph.bijective _ _ (_) (_) _ (k' TD₀')
  let a := Equiv.ofBijective _ hb
  let a' := Equiv.ofBijective _ hb'
  have ha : ∀ z, p1khJ h' T' ((a.trans a'.symm) z) = p1khJ h T z := fun z =>
    a'.apply_symm_apply _
  refine ⟨a.trans a'.symm, ha, fun TD TD' => ?_, fun i j x y g => ?_⟩
  · have b := k TD
    have b' := k' TD'
    rw [← e] at b'
    let _ := p1hmTop Φ
    let _ := (basicOf (t4gUC _ (p1hmObR_haut (T.fam h.hG)) (p1hmObR_fin _) (p1hmEx _)) TD).natTop
      (p1hmEP_hB _)
    let _ := (basicOf (t4gUC _ (p1hmObR_haut (T'.fam h'.hG)) (p1hmObR_fin _) (p1hmEx _))
      TD').natTop (p1hmEP_hB _)
    have c := b.homeomorph.trans b'.homeomorph.symm |>.isHomeomorph
    convert c using 1
    funext z
    exact b'.injective ((ha z).trans (b'.homeomorph.apply_symm_apply _).symm)
  · obtain ⟨V, τ, g, h1, h2, h3, h4, h5⟩ := (p1kk_shr_loc (h := h) (h' := h') hL i j x y g).base
    refine ⟨V, τ, g, h1, h2, h3, h5, fun b hb => hb'.injective ((ha _).trans ?_)⟩
    exact p1hm_π_iff.2 (h4 b hb)

end Base

/-- **The polyfold `Z` does not depend on the shrinking** of a family of charts. -/
theorem p1kk_Z_iso_shr {κ : Type} {Φ : κ → p1hmZCat.Uniformizer} {A : ∀ i, P1hmBd (Φ i)} {n : ℕ}
    (h : P1hmZH Φ A n) (T T' : P1hmShr Φ) : P1kkZIso h T h T' := p1kk_Z_iso h T h T' h.hAL

/-- **The space `Z` of all stable maps, with its polyfold structure over the shrunk charts, does not
depend on the choices** of the tree charts and of the shrinkings, without hypotheses. -/
theorem p1kk_Z_iso_all (B B' : P1hiBase) (T : P1hmShr (p1hiFam (B := B) (Q := p1kdAll B)))
    (T' : P1hmShr (p1hiFam (B := B') (Q := p1kdAll B'))) :
    P1kkZIso (p1kk_input B).zh T (p1kk_input B').zh T' :=
  p1kk_Z_iso (p1kk_input B).zh T (p1kk_input B').zh T' (p1kk_bd_loc_all B B')

end GWMemoir
