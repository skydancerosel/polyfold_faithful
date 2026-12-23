import GWMemoir.P1Kk9

/-!
# The bundles over two charts on the chain with the same twist and two tree charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Lemma 3.17, §3.6
(Proposition 3.39) and Theorem 1.8.  The conditions of `GWMemoir.P1Kk7` for the charts on the chain
of three spheres, over two tree charts `C`, `C'`: the twist and the labelling are the same, the
radii are arbitrary.  The points `(a₁, a₂, x)` and `(a₁, a₂, S x)` have the same object, and the
forms are represented by `w` and by `R w`.

* `p1kk10_eqC`: the objects are equal;
* `p1kk10_datC`: the conditions of the comparison;
* **`p1kk10_locC`**: the bundles are locally comparable at the points over `a₁ = a₂ = 0`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.CylinderSobolev Polyfold.GroupoidalCategory Polyfold.StrongBundle
open GWMemoir.Neck (IsCutoff stdCutoff isCutoff_stdCutoff)

noncomputable section

namespace GWMemoir

section C3

variable {C C₀ : NTChart chain3 ntCentre3}

set_option hygiene false in
local notation "C'" => p1kkRe C C₀
set_option hygiene false in
local notation "OA" => p1hhO C isCutoff_stdCutoff D
set_option hygiene false in
local notation "OB" => p1hhO C' isCutoff_stdCutoff D'

/-- The change of atlas on the readings of the forms. -/
theorem p1kk10_relC {R : ScOperator (ntFib C) (ntFib C')}
    (hR : ∀ (ξ : Form E2 chain3.X) (w : (ntFib C) 0), IsAntiOff jStd chain3.X ntCentre3.fold ξ →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 →
      IsFormRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ (R 0 w).1)
    {T : P1hdTw chain3.X} {τ : Equiv.Perm (Fin 3)} {a : ℂ × ℂ} {η : Section E2 chain3.X}
    {w : (ntFib C) 0} {d : ℝ} {α β : StableMap omS2 3 3 d} (hαβ : α = β)
    (haut : ∀ g : α.Iso α, g = StableMap.Iso.refl α) {ζ : Form E2 α.dom} {ζ' : Form E2 β.dom}
    (hz : HEq ζ ζ') (H : P1kdOut C T τ a η w α ζ) : P1kdInt C' T τ a η (R 0 w) β ζ' where
  t00 h₁ h₂ := by
    obtain ⟨F, ⟨F1, F2⟩, F3⟩ := H.t00 h₁ h₂
    exact ⟨F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩
  t01 h₁ h₂ := by
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := H.t01 h₁ h₂
    exact ⟨hm, F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩
  t10 h₁ h₂ := by
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := H.t10 h₁ h₂
    exact ⟨hm, F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩
  t11 h₁ h₂ := by
    obtain ⟨hm, F, ⟨F1, F2⟩, F3⟩ := H.t11 h₁ h₂
    exact ⟨hm, F, hR _ _ F1 F2, p1kk8_int hαβ haut hz F3⟩

variable (h1 : ∀ j, C.A.s0 j = 1) (h1' : ∀ j, C₀.A.s0 j = 1) {D D' : P1hhDat}
  (h : P1hhOK C D) (h' : P1hhOK C' D') (hA : D'.A = D.A) (hl : D'.lab = D.lab)

lemma p1kk10_dom01 (l l' : Equiv.Perm (Fin 3)) (a a' : ℂ) (hl : l' = l) (ha : a' = a)
    (h1 h2 h1' h2') :
    p1CDom01F l a h1 h2 = p1CDom01F l' a' h1' h2' := by
  subst hl ha; rfl

lemma p1kk10_dom10 (l l' : Equiv.Perm (Fin 3)) (a a' : ℂ) (hl : l' = l) (ha : a' = a)
    (h1 h2 h1' h2') :
    p1CDom10F l a h1 h2 = p1CDom10F l' a' h1' h2' := by
  subst hl ha; rfl

lemma p1kk10_dom11 (l l' : Equiv.Perm (Fin 3)) (a a' b b' : ℂ) (hl : l' = l) (ha : a' = a)
    (hb : b' = b) (h1 h2 h3 h4 h1' h2' h3' h4') :
    p1CDom11F l a b h1 h2 h3 h4 = p1CDom11F l' a' b' h1' h2' h3' h4' := by
  subst hl ha hb; rfl

include hA hl in
/-- **The points with the same parameters and the same section have the same object.** -/
theorem p1kk10_eqC (hL : C.L = p1NLoc) (hL' : (C').L = p1NLoc) (x : OA) (x' : OB)
    (ha : x'.1.1 = x.1.1) (hη : ntocEta C' x'.1.2 = ntocEta C x.1.2) :
    p1hhObj h x = p1hhObj h' x' := by
  have hU : p1hhU C' x'.1.2 = p1hhU C x.1.2 := by
    unfold p1hhU
    rw [hη, hL, hL']
  have e₁ : x'.1.1.1 = x.1.1.1 := congrArg Prod.fst ha
  have e₂ : x'.1.1.2 = x.1.1.2 := congrArg Prod.snd ha
  by_cases h₁ : x.1.1.1 = 0 <;> by_cases h₂ : x.1.1.2 = 0
  · obtain ⟨d, u⟩ := p1hhObj_dom_u_00 h x h₁ h₂
    obtain ⟨d', u'⟩ := p1hhObj_dom_u_00 h' x' (e₁.trans h₁) (e₂.trans h₂)
    refine p1kk7_map_ext (d.trans ((congrArg chain3Dom hl.symm).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [hU, hA]
  · obtain ⟨d, u⟩ := p1hhObj_dom_u_01 h x h₁ h₂
    obtain ⟨d', u'⟩ := p1hhObj_dom_u_01 h' x' (e₁.trans h₁) (e₂ ▸ h₂)
    refine p1kk7_map_ext (d.trans ((p1kk10_dom01 _ _ _ _ hl e₂ _ _ _ _).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [hU, hA, e₂]
  · obtain ⟨d, u⟩ := p1hhObj_dom_u_10 h x h₁ h₂
    obtain ⟨d', u'⟩ := p1hhObj_dom_u_10 h' x' (e₁ ▸ h₁) (e₂.trans h₂)
    refine p1kk7_map_ext (d.trans ((p1kk10_dom10 _ _ _ _ hl e₁ _ _ _ _).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [hU, hA, e₁]
  · obtain ⟨d, u⟩ := p1hhObj_dom_u_11 h x h₁ h₂
    obtain ⟨d', u'⟩ := p1hhObj_dom_u_11 h' x' (e₁ ▸ h₁) (e₂ ▸ h₂)
    refine p1kk7_map_ext
      (d.trans ((p1kk10_dom11 _ _ _ _ _ _ hl e₁ e₂ _ _ _ _ _ _ _ _).trans d'.symm))
      (u.trans (HEq.trans ?_ u'.symm))
    rw [hU, hA, e₁, e₂]

/-- The set of the points `(a, x)` such that `(a, S x)` satisfies the bounds of the second
chart. -/
def p1kk10GC (D' : P1hhDat) (S : ScOperator (ntEuSc C) (ntEuSc C')) :
    Set ((parDom (ℂ × ℂ) (ntEuSc C)) 0) :=
  {y | ‖y.1‖ < ntA0 C'} ∩ ({y | ‖y.1‖ < ntSpA1 C'} ∩ ({y | ‖y.1‖ < p1cuRho C'} ∩
    ({y | ‖y.1‖ < D'.s} ∩ {y | ‖S 0 y.2‖ < D'.r})))

lemma p1kk10GC_isOpen (S : ScOperator (ntEuSc C) (ntEuSc C')) : IsOpen (p1kk10GC D' S) := by
  have c0 : Continuous fun y : (parDom (ℂ × ℂ) (ntEuSc C)) 0 => ‖y.1‖ := continuous_fst.norm
  exact (isOpen_lt c0 continuous_const).inter ((isOpen_lt c0 continuous_const).inter
    ((isOpen_lt c0 continuous_const).inter ((isOpen_lt c0 continuous_const).inter
      (isOpen_lt ((S 0).continuous.comp continuous_snd).norm continuous_const))))

/-- A point `(0, x)` with `‖S x‖` small is in this set. -/
lemma p1kk10GC_mem {S : ScOperator (ntEuSc C) (ntEuSc C')}
    {y : (parDom (ℂ × ℂ) (ntEuSc C)) 0} (ha : y.1 = 0) (hS : ‖S 0 y.2‖ < D'.r) :
    y ∈ p1kk10GC D' S := by
  refine ⟨?_, ?_, ?_, ?_, hS⟩
  · change ‖y.1‖ < _
    rw [ha, norm_zero]; exact ntA0_pos _
  · change ‖y.1‖ < _
    rw [ha, norm_zero]; exact ntSpA1_pos _
  · change ‖y.1‖ < _
    rw [ha, norm_zero]; exact p1cuRho_pos _
  · change ‖y.1‖ < _
    rw [ha, norm_zero]; exact D'.spos

variable (F : P1hzFit C D.r) (F' : P1hzFit C' D'.r)

include h1 h1' hA hl in
/-- **The conditions of the comparison on the chain.** -/
theorem p1kk10_datC {S : ScOperator (ntEuSc C) (ntEuSc C')}
    (hS : ∀ x, ntocEta C' (S 0 x) = ntocEta C x) {R : ScOperator (ntFib C) (ntFib C')}
    (hR : ∀ (ξ : Form E2 chain3.X) (w : (ntFib C) 0), IsAntiOff jStd chain3.X ntCentre3.fold ξ →
      IsFormRep (A := C.ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ w.1 →
      IsFormRep (A := (C').ntAtlas) (δ := C.δ) (h0 := C.h0) (hmono := C.hmono) ξ (R 0 w).1) :
    P1kk7Dat (Φ := p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C))
      (Φ' := p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C'))
      (fun y : ULift.{1} OA => p1hhObj h y.down) (fun y v ζ => (p1hzAt F h y.down).Rep v ζ)
      (fun y : ULift.{1} OB => p1hhObj (C := C') h' y.down)
      (fun y v ζ => (p1hzAt (C := C') F' h' y.down).Rep v ζ)
      (p1kk10GC D' S) S R := by
  have key : ∀ (y : ULift.{1} OA) (y' : ULift.{1} OB), y'.down.1 = p1kkPar S y.down.1 →
      p1hhObj h y.down = p1hhObj (C := C') h' y'.down := fun y y' e =>
    p1kk10_eqC h h' hA hl F.hL F'.hL y.down y'.down (congrArg Prod.fst e)
      ((congrArg (fun z => ntocEta C' z) (congrArg Prod.snd e)).trans (hS y.down.1.2))
  refine ⟨p1kk10GC_isOpen S, fun y hy => hy.1, fun y hy hyO => ?_, fun y y' _ e => key y y' e,
    fun y y' hy e v t ζ ζ' ht hz hv => ?_⟩
  · obtain ⟨m1, m2, -, -⟩ := (p1cuO_mem_iff C isCutoff_stdCutoff).1 hyO.1
    obtain ⟨-, k1, k2, k3, k4⟩ := hy
    refine ⟨(p1cuO_mem_iff C' isCutoff_stdCutoff).2 ⟨k1, ?_, k4, k2⟩, k3⟩
    refine p1kk7_proj h1 h1' isCutoff_stdCutoff (a := p1ccrPar y.1)
      ((LinearIsometryEquiv.norm_map p1ccrPar y.1).trans_lt m1)
      ((LinearIsometryEquiv.norm_map p1ccrPar y.1).trans_lt k1) (η := ntocEta C y.2)
      (ntocEta_spec C y.2).2.2.1 ?_ m2
    have k := (ntocEta_spec C' (S 0 y.2)).2.2.1
    rw [hS] at k
    exact k
  · obtain ⟨m1, m2⟩ := p1kd4_out F h y.down v ζ hv
    have ha : y'.down.1.1 = y.down.1.1 := congrArg Prod.fst e
    have hη : ntKEta C' y'.down.1.2 = ntKEta C y.down.1.2 := by
      rw [p1buc9_eta, p1buc9_eta]
      exact (congrArg (ntocEta C') (congrArg Prod.snd e)).trans (hS y.down.1.2)
    refine p1kd4_in F' h' y'.down (R 0 v.1.down) t ζ' ?_ (p1kk8_anti (key y y' e) hz m1) ?_
    · have k : ∀ (p : ℂ × ℂ) (z : (ntFib C') 0), y'.down.1.1 = p →
          (p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam C')).P p 0 z =
            p1b3Rho C' (p1bcCL C' 0 y'.down.1).1 0 z := by
        rintro _ z rfl
        rfl
      exact ht.trans (k _ _ ha)
    · rw [hη, ha, hA, hl]
      exact p1kk10_relC hR (key y y' e) (p1hh_aut h _) hz m2

variable {ι ι' : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs : p1hhOb C isCutoff_stdCutoff h ⊆ ⋃ i, Ob i)
  {Ob' : ι' → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut' : ∀ α ∈ ⋃ i, Ob' i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  (hs' : p1hhOb C' isCutoff_stdCutoff h' ⊆ ⋃ i, Ob' i)

include hA hl in
/-- **The bundles over two charts on the chain with the same twist** and two tree charts are locally
comparable at the points over `a₁ = a₂ = 0` with the same section. -/
theorem p1kk10_locC (hσ : ∃ e : C.s = 2, C.σ = ntSig3 ∘ Fin.cast e)
    (hσ' : ∃ e : (C').s = 2, (C').σ = ntSig3 ∘ Fin.cast e) {κw Dw : ℝ} (hW : P1ndtWt C.δ κw Dw)
    (q : (p1hzBd F h haut hs).toB.O) (q' : (p1hzBd F' h' haut' hs').toB.O)
    (ha : (ULift.down q : OA).1.1 = 0) (ha' : (ULift.down q' : OB).1.1 = 0)
    (hη : ntocEta C' (ULift.down q' : OB).1.2 = ntocEta C (ULift.down q : OA).1.2) :
    P1zbLocAt (p1hzBd F h haut hs).toB (p1hzBd F' h' haut' hs').toB q q' := by
  obtain ⟨S, hS⟩ := p1kk_exists_C (C := C) (C₀ := C₀) F.h1 hσ F'.h1 hσ' hW
  obtain ⟨S', hS'⟩ := p1kk_exists_C (C := C') (C₀ := C) F'.h1 hσ' F.h1 hσ hW
  obtain ⟨R, hR⟩ := p1kk_exists_fib (C := C) (C₀ := C₀) F.h1 F'.h1
  obtain ⟨R', hR'⟩ := p1kk_exists_fib (C := C') (C₀ := C) F'.h1 F.h1
  have d := p1kk10_datC F.h1 F'.h1 h h' hA hl F F' hS hR
  have d' := p1kk10_datC (C := C') (C₀ := C) F'.h1 F.h1 h' h hA.symm hl.symm F' F hS' hR'
  have inj : ∀ (C : NTChart chain3 ntCentre3) (x y : (ntEuSc C) 0),
      ntocEta C x = ntocEta C y → x = y := fun C x y hxy => by
    have k := (ntocEta_spec C x).2.2.1
    rw [hxy] at k
    exact Subtype.ext (ntRep_unique C k (ntocEta_spec C y).2.2.1)
  have e : (ULift.down q' : OB).1 = p1kkPar S (ULift.down q : OA).1 :=
    Prod.ext (ha'.trans ha.symm) (inj _ _ _ (hη.trans (hS _).symm))
  have e' : (ULift.down q : OA).1 = p1kkPar S' (ULift.down q' : OB).1 :=
    Prod.ext (ha.trans ha'.symm) (inj _ _ _ (hη.symm.trans (hS' _).symm))
  refine p1kk7_locAt (p1kd_good F h) (p1kd_good F' h') (fun y => p1hh_aut h _)
    (fun y => p1hh_aut h' _)
    (fun y y' hy => ULift.ext _ _ ((p1hh_iso_iff h F.h1 F.hL _ _).1 hy))
    (fun y y' hy => ULift.ext _ _ ((p1hh_iso_iff h' F'.h1 F'.hL _ _).1 hy)) d d' ?_ ?_ e
  · exact p1kk10GC_mem ha ((congrArg (fun z => ‖z.2‖) e).symm.trans_lt
      ((p1cuO_mem_iff C' isCutoff_stdCutoff).1 (ULift.down q' : OB).2.1).2.2.1)
  · exact p1kk10GC_mem ha' ((congrArg (fun z => ‖z.2‖) e').symm.trans_lt
      ((p1cuO_mem_iff C isCutoff_stdCutoff).1 (ULift.down q : OA).2.1).2.2.1)

end C3

end GWMemoir
