import GWMemoir.P1Hq9

/-!
# Theorem 1.12 over the space `Z` of a family of charts

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9), for
`Z̄_{0,3}(ℙ¹, [ℙ¹])`: a family of charts with bundle data which satisfies `P1hmZH` with index `6`, a
locally finite shrinking `S` of it, and the natural orientation of `∂̄_J`.

* `p1hqGev`, `p1hqZev`: the evaluation maps;
* `P1hqCmp`: the charts are comparable, at the solutions, to those of the small families;
* **`p1hq_exists_small`**: small families with the inputs of Theorem 1.12 exist below every size;
* **`p1hq_Z_inv`**: `∂Z = ∅` and the invariant for the natural orientation.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint
open Polyfold.GroupoidalCategory Polyfold.StrongPolyfoldBundle Polyfold.PolyfoldClass

noncomputable section

namespace GWMemoir

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

/-! ## 1. The evaluation maps -/

section Glue

variable {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hfin : ∀ i, ∀ α ∈ Ob i, ∀ β ∈ Ob i, Finite (StableMap.Iso α β)}
  {Ψ : ∀ i, (gwSub (Ob i) (hfin i)).Uniformizer}
  (hcov : ∀ α : (t4gCat Ob haut).Obj, ∃ i x, (t4gPsi Ob haut hfin Ψ i).obj x = α)
  (hG : ∀ i, Subsingleton (Ψ i).G) (hne : ∀ i, Nonempty (Ψ i).O)
  (hB : (t4gUC Ob haut hfin Ψ).HasClassUniformizers)
  (H : Theorem_3_13 (t4gUC Ob haut hfin Ψ) (t4gCS Ob haut hfin Ψ))
  (hPF : PointFinite (t4gUC Ob haut hfin Ψ))
  (h322 : Theorem_3_22 (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF))
  (h16 : Theorem_1_6_sc (t4gUC Ob haut hfin Ψ) (gwTransitionData H t4g_csClosed hPF) hB)
  {A : ∀ i, P1hmBd (t4gPsi Ob haut hfin Ψ i)}
  (hA : ∀ i, (A i).Ok (6 : ℕ)) (hAL : ∀ i j, P1zbLoc (A i).toB (A j).toB) (k' : ℕ) (δ' : ℝ)

/-- The evaluation maps `ev : Z → (S²)³` of the space `Z` of a point-finite family. -/
def p1hqGev (hev : Evaluation_ScSmooth E2 S2 hB H t4g_csClosed hPF h322 h16
      (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut))) :
    ScMap (p1hmW hcov hG hne hB H hPF h322 h16 hA hAL).polyfold (powClass E2 S2 3) :=
  gwEv hev (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL)

theorem p1hqGev_toFun (hev : Evaluation_ScSmooth E2 S2 hB H t4g_csClosed hPF h322 h16
      (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut))) :
    (p1hqGev hcov hG hne hB H hPF h322 h16 hA hAL hev).toFun =
      evOrbit (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)) := toFun_gwEv _ _

end Glue

/-! ## 2. Small families with the inputs of Theorem 1.12 -/

/-- The smaller of two sizes. -/
def p1hqInf (σ σ' : P1zbSz) : P1zbSz where
  N c := min (σ.N c) (σ'.N c)
  T c := min (σ.T c) (σ'.T c)
  C c := min (σ.C c) (σ'.C c)
  hN c := lt_min (σ.hN c) (σ'.hN c)
  hT c := lt_min (σ.hT c) (σ'.hT c)
  hC c := lt_min (σ.hC c) (σ'.hC c)

theorem p1hq_adm_left {σ σ' : P1zbSz} {X : P1zbFam} (h : P1zbAdm (p1hqInf σ σ') X) :
    P1zbAdm σ X :=
  ⟨⟨fun s j => (h.fit.rN s j).trans (min_le_left _ _),
    fun j => (h.fit.rT j).trans (min_le_left _ _),
    fun s j => (h.fit.rC s j).trans (min_le_left _ _)⟩, h.mid⟩

theorem p1hq_adm_right {σ σ' : P1zbSz} {X : P1zbFam} (h : P1zbAdm (p1hqInf σ σ') X) :
    P1zbAdm σ' X :=
  ⟨⟨fun s j => (h.fit.rN s j).trans (min_le_right _ _),
    fun j => (h.fit.rT j).trans (min_le_right _ _),
    fun s j => (h.fit.rC s j).trans (min_le_right _ _)⟩, h.mid⟩

/-- **Below every size there is a small family with the inputs of Theorem 1.12**: it contains all
solutions, and for its natural orientation the inputs `P1hqGood` hold. -/
theorem p1hq_exists_small {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) (σ₀ : P1zbSz) :
    ∃ (X : P1zbFam) (_ : P1zbAdm σ X) (_ : P1zbAdm σ₀ X) (HX : P1zbIn X) (τ : P1zbTr X HX)
      (o : τ.Or) (w : τ.dat.Wit o), τ.Nat o ∧ P1hqGood τ.dat o w ∧ P1zfAll X.F := by
  obtain ⟨σ', h⟩ := p1zb_dat_of_model (p1hqInf σ σ₀)
  obtain ⟨M, hM, -, hw⟩ := p1wi_exists_model σ'
  obtain ⟨X, hX, HX, τ, e, hall⟩ := h M hM hw
  obtain ⟨o, hn, w⟩ := τ.nat_exists S (p1hq_adm_left hX)
  have hg : ∀ (o : τ.dat.Or) (w : τ.dat.Wit o), P1hqGood τ.dat o w := by
    rw [e]; exact p1hq_good M
  exact ⟨X, p1hq_adm_left hX, p1hq_adm_right hX, HX, τ, o, w, hn, hg o w, hall⟩

/-! ## 3. The space `Z` -/

section Z

variable {ι κ : Type} {Ob : ι → Set (StableMap omS2 3 3 p1zfd)}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}

/-- **The charts of a family are comparable, at the solutions, to the charts of all small families
below some size.** -/
def P1hqCmp {Φ : κ → (t4gCat Ob haut).Uniformizer} (A : ∀ i, P1hmBd (Φ i)) : Prop :=
  ∃ σ₀ : P1zbSz, ∀ X : P1zbFam, P1zbAdm σ₀ X → ∀ HX : P1zbIn X, P1hqLoc A X HX

variable {Φ : κ → (t4gCat Ob haut).Uniformizer} {A : ∀ i, P1hmBd (Φ i)}
  (h : P1hmZH Φ A (6 : ℕ)) (T : P1hmShr Φ)

/-- The conditions at the solutions pass to a shrinking. -/
theorem P1hqSol.shr (hs : P1hqSol Φ A) : P1hqSol _ (p1hmZA h T) where
  zero i x hx := hs.zero i.1 x.1 hx
  cls i x hx := hs.cls i.1 x.1 hx
  cov α hα := by
    obtain ⟨i, x, ⟨g⟩⟩ := hs.cov α hα
    obtain ⟨j, y, hy, e⟩ := T.cover (p1hmπ Φ i x)
    obtain ⟨g'⟩ := p1hm_π_iff.1 e
    exact ⟨⟨j, y, hy⟩, ⟨y, hy⟩, ⟨g'.trans g⟩⟩

/-- The comparison passes to a shrinking. -/
theorem P1hqLoc.shr {X : P1zbFam} {HX : P1zbIn X} (hl : P1hqLoc A X HX) :
    P1hqLoc (p1hmZA h T) X HX := fun i z j w hz hw =>
  (p1hmBR_locAt (A := (A i.1).toB) (T.V i.1) (T.isOpen i.1) (h.ok i.1).good z).trans
    (hl i.1 z.1 j w hz hw)

variable {k' : ℕ} {δ' : ℝ}

/-- The evaluation maps `ev : Z → (S²)³`. -/
abbrev p1hqZev : ScMap (p1hmZW h T).polyfold (powClass E2 S2 3) :=
  p1hqGev (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T) (p1hmEP_hB _)
    (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _) (p1hmZ_16 h T _)
    (p1hmZA_ok h T) (p1hmZA_loc h T) (p1hmZ_bundle h T).2.2

set_option maxHeartbeats 1000000 in -- the model bundle over all charts is large
/-- The invariant from one small family. -/
theorem p1hq_Z_inv_of (hO : ∀ i, P1hpOr (A i).toB) (hs : P1hqSol Φ A) (o : P1hpZOr h T k' δ')
    (ho : P1hpZNat h T o) {σ : P1zbSz} {ρ : P1zfRho} (S : P1zbSys σ ρ) {X : P1zbFam}
    (hX : P1zbAdm σ X) {HX : P1zbIn X} (τ : P1zbTr X HX) {oX : τ.Or} (hoX : τ.Nat oX)
    {w : τ.dat.Wit oX} (gd : P1hqGood τ.dat oX w) (hall : P1zfAll X.F) (hl : P1hqLoc A X HX) :
    P1jcInv (p1hmZDbar h T k' δ') (p1hpZ_rep h T hO o ho) (p1hqZev h T) := by
  have a1 := hs.shr h T
  have a2 := hl.shr h T
  have a3 := p1hmZA_or h T hO
  have a4 := (p1hmZ_bundle h T).2.2
  have a5 := p1hmZ_index h T k' δ'
  exact p1hq_fam_inv (p1hmEP_obj (T.fam h.hG)) (T.hG' h.hG) (p1hmZ_ne h T)
    (p1hmEP_hB _) (p1hmZ_313 h T) (p1hmEP_pointFinite (T.pf h.hG)) (p1hmZ_322 h T _)
    (p1hmZ_16 h T _) (p1hmZA_ok h T) (p1hmZA_loc h T) S hX τ hoX gd hall a1 a2 a3 ho a4 a5

/-- **Memoir Theorem 1.12 over the space `Z` of a family of charts**, for the natural orientation.

Let `Φ` be a family of charts with bundle data `A` which satisfies the conditions `P1hmZH` with
index `6`, the condition `P1hpOr` of the natural orientation, the conditions `P1hqSol` at the
solutions, and is comparable to the small families at the solutions (`P1hqCmp`).  Then for every locally finite
shrinking `T` and the orientation `o` of `∂̄_J` which is complex at the smooth maps: `∂Z = ∅`, the
solution set of `∂̄_J` is compact, the index is `6`, control pairs exist, for every control pair
admissible perturbations exist, and for all of them the integral of `ev₁^*α₁ ∧ ev₂^*α₂ ∧ ev₃^*α₃` is
`∫α₁ · ∫α₂ · ∫α₃` for all smooth `2`-forms on `S²`. -/
theorem p1hq_Z_inv (hO : ∀ i, P1hpOr (A i).toB) (hs : P1hqSol Φ A) (hl : P1hqCmp A)
    (o : P1hpZOr h T k' δ') (ho : P1hpZNat h T o) :
    (p1hmZW h T).polyfold.boundary = ∅ ∧
      P1jcInv (p1hmZDbar h T k' δ') (p1hpZ_rep h T hO o ho) (p1hqZev h T) := 
  And.intro (p1hmZ_bundle h T).1 <|
    p1zb_exists_sys.elim fun _ e => e.elim fun _ S => hl.elim fun σ₀ hl =>
    (p1hq_exists_small S σ₀).elim fun X e => e.elim fun hX e => e.elim fun hX₀ e =>
    e.elim fun HX e => e.elim fun τ e => e.elim fun _ e => e.elim fun _ e =>
    p1hq_Z_inv_of h T hO hs o ho S hX τ e.1 e.2.1 e.2.2 (hl X hX₀ HX)

end Z

end GWMemoir
