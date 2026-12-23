import GWMemoir.P1Hq10

/-!
# The section `∂̄_J` over a family of charts, for every compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorems 1.8, 1.11 and 1.12
(pp. 7–9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])`: `ψ : (S², jStd) → (S², J)` is biholomorphic and the objects
of `Z` are read as the stable maps `ψ ∘ u`.

* `p1hqLab`: the maps `ψ ∘ u`; `p1hqFibJ`, **`p1hqDbarJ`**: the fibre representation and `∂̄_J`;
* **`p1hq_dbarJ_eq`**: it is the section `∂̄_{jStd}` of the maps `u`;
* `p1hqValJ`, **`p1hq_valJ_zero`**: the vector of `∂̄_J (ψ ∘ u)`; it vanishes exactly when `ψ ∘ u`
  is `J`-holomorphic;
* `p1hqEvJ`: the evaluation at the maps `ψ ∘ u`.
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

lemma p1hq_d_pos : 0 < p1zfd := p1mob8CT.hδ0

lemma p1hq_d_le : p1zfd ≤ 2 * Real.pi := (p1mob8CT.hδ 0).le

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

section Push

/-- The stable map `ψ ∘ α`. -/
def p1hqPush (α : StableMap omS2 3 3 p1zfd) : StableMap omS2 3 3 p1zfd :=
  U.push hJ le_rfl p1hq_d_pos p1hq_d_le α

@[simp] lemma p1hqPush_u (α : StableMap omS2 3 3 p1zfd) (y : α.dom.S) :
    (p1hqPush U hJ α).u y = U.ψ (α.u y) := rfl

lemma p1hqPush_dbar (α : StableMap omS2 3 3 p1zfd) :
    (p1hqPush U hJ α).dbar J = fun y => (p1jcD U.ψ (α.u y)).comp (α.dbar jStd y) :=
  funext fun y => U.dbar α.u y

lemma p1hqPush_zero (α : StableMap omS2 3 3 p1zfd) :
    (p1hqPush U hJ α).dbar J = 0 ↔ α.dbar jStd = 0 := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun y => U.dbar_eq_zero_iff α.u y

lemma p1hqPush_cont (α : StableMap omS2 3 3 p1zfd)
    (h : IsContForm (p1hqPush U hJ α).u ((p1hqPush U hJ α).dbar J)) :
    IsContForm α.u (α.dbar jStd) := by
  rw [p1hqPush_dbar U hJ α] at h
  exact p1jc_isContForm_of U.ψ U.D_symm α.continuous h

/-- Every `J`-holomorphic stable map of arithmetic genus zero and class `[ℙ¹]` is `ψ ∘ α` for a
solution `α` for `jStd`, up to isomorphisms. -/
theorem p1hqPush_sol {β : StableMap omS2 3 3 p1zfd} (hβ : P1jcSol J β) :
    ∃ α : StableMap omS2 3 3 p1zfd, P1soSol α ∧
      ∀ γ, Nonempty (γ.Iso α) → Nonempty (β.Iso (p1hqPush U hJ γ)) := by
  have h3 : (3 : ℕ) ≤ 3 := le_rfl
  have h1 := U.push_pull hJ h3 p1hq_d_pos p1hq_d_le β
  refine ⟨U.pull hJ h3 p1hq_d_pos p1hq_d_le β,
    (U.sol_iff hJ h3 p1hq_d_pos p1hq_d_le _).1 (by rw [h1]; exact hβ), fun γ ⟨f⟩ => ?_⟩
  have g := U.isoEquiv hJ h3 p1hq_d_pos p1hq_d_le _ _ f.symm
  rw [h1] at g
  exact ⟨g⟩

end Push

section Fam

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

variable (Ob haut) in
/-- **The labelling of `Z` by the maps `ψ ∘ u`**, with the isomorphisms of the maps `u`. -/
def p1hqLab : StableMapLabel omS2 3 3 p1zfd (t4gCat Ob haut) where
  obj a := p1hqPush U hJ a.1
  iso φ := U.isoEquiv hJ le_rfl p1hq_d_pos p1hq_d_le _ _
    ((subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)).iso φ)

/-- **The fibre representation for `J`**: `∂̄_J (ψ ∘ u)` as an element of the fibre of `W`. -/
def p1hqFibJ := mbFibRep (Jt := J) (p1hmLU_hcov hcov hne hB H hPF h322 h16)
  (P1hmGl hne hB H hPF h322 h16 hA hAL) (p1hmLU_hG hG hne hB H hPF h322 h16)
  (p1hmLU_mem hne hB H hPF h322 h16) (p1hmGl_spec hne hB H hPF h322 h16 hA hAL).1
  (p1hqLab U hJ Ob haut) (fun i => (A i).g) (p1hmGl_spec hne hB H hPF h322 h16 hA hAL).2
  (fun i x h => (hA i).hz0 x ((p1hqPush_zero U hJ _).1 h))
  (fun i x h hc => (p1hqPush_zero U hJ _).2 ((hA i).hz1 x h (p1hqPush_cont U hJ _ hc))) k' δ'

theorem p1hqFibJ_dom : DbarInDom (p1hqFibJ U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ') :=
  mbFibRep_dbarInDom _ _ _ _ _ _ _ _ _ _ _ _

/-- **`∂̄_J` is given in the charts by sc-Fredholm sections** (memoir Propositions 4.7, 4.23,
4.25). -/
theorem p1hqJ_crProps : CRProps (p1hmFb hcov hG hne hB H hPF h322 h16 hA hAL)
    (p1hm_3_39 hcov hG hne hB H hPF h322 h16 hA hAL)
    (p1hqFibJ U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ')
    (p1hqFibJ_dom U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ')
    (p1hmCover hcov hG hne hB H hPF h322 h16 hA hAL) :=
  mb_crProps _ _ _ _ _ _ _ _ _ _ _ _ (fun i => (hA i).h47) (fun i => (hA i).hch)

/-- **The Cauchy–Riemann section `∂̄_J` of `W → Z` for `J`** (memoir Theorem 1.11): on the object `u`
it is the vector of `W_u` of the form `∂̄_J (ψ ∘ u)`. -/
def p1hqDbarJ : FredholmSection (p1hmW hcov hG hne hB H hPF h322 h16 hA hAL) :=
  dbarSection (t4g_tangentFaithful hG) (t4g_locallyFaithful hG) _ _ _ _ _
    (p1hqJ_crProps U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ')

/-- **The vector of `∂̄_J (ψ ∘ u)`** in the fibre `W_u`. -/
def p1hqValJ (a : (t4gCat Ob haut).Obj) :
    mbFibre (p1hmLU_hcov hcov hne hB H hPF h322 h16) (D := p1hmLD hne hB H hPF h322 h16 A) a :=
  (p1hqFibJ U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ').dbar
    (p1hqFibJ_dom U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ') a

theorem p1hqFibJ_val (a : (t4gCat Ob haut).Obj) :
    (p1hqFibJ U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ').dbar
      (p1hqFibJ_dom U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ') a =
    mbDbar (p1hmLU_hcov hcov hne hB H hPF h322 h16) (fun i => (A i).g) a := by
  unfold p1hqFibJ mbFibRep
  exact lineFibreRepW_dbar _ _ _ _ _ _ _ _ _ _

/-- **`∂̄_J` for the maps `ψ ∘ u` and `∂̄_{jStd}` for the maps `u` are the same section of
`W → Z`.** -/
theorem p1hq_dbarJ_eq : p1hqDbarJ U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ' =
    p1hmDbar hcov hG hne hB H hPF h322 h16 hA hAL k' δ' :=
  (p1jc_dbarSection_congr (t4g_tangentFaithful hG) (t4g_locallyFaithful hG)
    (p1hm_crProps hcov hG hne hB H hPF h322 h16 hA hAL k' δ')
    (p1hqJ_crProps U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ')
    fun a => (lineFibreRepW_dbar _ _ _ _ _ _ _ _ _ a).trans
      (p1hqFibJ_val U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ' a).symm).symm

/-- **The zeros of `∂̄_J`**: the vector of `∂̄_J (ψ ∘ u)` vanishes exactly when `ψ ∘ u` is
`J`-holomorphic. -/
theorem p1hq_valJ_zero (hz : ∀ i x, (A i).g x = 0 → ((A i).toB.ob x).dbar jStd = 0)
    (a : (t4gCat Ob haut).Obj) :
    p1hqValJ U hJ hcov hG hne hB H hPF h322 h16 hA hAL k' δ' a = 0 ↔
      ((p1hqLab U hJ Ob haut).obj a).IsHolomorphic J := by
  unfold p1hqValJ
  rw [p1hqFibJ_val]
  have h1 := mbDbar_zero0 (p1hmLU_hcov hcov hne hB H hPF h322 h16)
    (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut)) (fun i => (A i).g) (fun i => (hA i).hz0) a
  have h2 : mbDbar (p1hmLU_hcov hcov hne hB H hPF h322 h16) (fun i => (A i).g) a = 0 →
      a.1.dbar jStd = 0 := by
    have h := hz (mbH (p1hmLU_hcov hcov hne hB H hPF h322 h16) a)
      (mbQ (p1hmLU_hcov hcov hne hB H hPF h322 h16) a)
    have q := congrArg Subtype.val (mbQ_spec (p1hmLU_hcov hcov hne hB H hPF h322 h16) a)
    intro h0
    have h' := h h0
    change StableMap.dbar jStd (Subtype.val _) = 0 at h'
    rw [← q]; exact h'
  exact ⟨fun h x => congrFun ((p1hqPush_zero U hJ a.1).2 (h2 h)) x,
    fun h => h1 ((p1hqPush_zero U hJ a.1).1 (funext h))⟩

/-- **The evaluation for `J`**: `ev = (ev₁, ev₂, ev₃) : Z → (S²)³` at the marked points of the maps
`ψ ∘ u`. -/
def p1hqEvJ (hev : Evaluation_ScSmooth E2 S2 hB H t4g_csClosed hPF h322 h16
      (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut))) :
    ScMap (p1hmW hcov hG hne hB H hPF h322 h16 hA hAL).polyfold (powClass E2 S2 3) :=
  p1jcEv (p1hqGev hcov hG hne hB H hPF h322 h16 hA hAL hev) U

/-- **`ev` takes the class of `u` to `(ψ(u(z₁)), ψ(u(z₂)), ψ(u(z₃)))`.** -/
theorem p1hqEvJ_toFun (hev : Evaluation_ScSmooth E2 S2 hB H t4g_csClosed hPF h322 h16
      (subLabel (⋃ i, Ob i) (t4gOb_finite Ob haut))) :
    (p1hqEvJ U hcov hG hne hB H hPF h322 h16 hA hAL hev).toFun =
      evOrbit (p1hqLab U hJ Ob haut) := by
  unfold p1hqEvJ
  rw [p1jc_ev_toFun, p1hqGev_toFun]
  funext z
  induction z using Quotient.inductionOn with | h a => rfl

end Fam

end GWMemoir
