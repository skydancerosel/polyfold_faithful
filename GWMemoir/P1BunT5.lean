import GWMemoir.P1BunT4
import GWMemoir.P1BunW13

/-!
# The fibre charts of the nodal charts `N_{s,j}`, `T_j`, `C_{s,j}` from ambient fibre maps

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.6 (pp. 91–98,
Proposition 3.39, with Lemma 3.17 and Theorem 2.55 for the fibres) and Section 4 (Theorem 1.12,
p. 9), for `Z̄_{0,3}(ℙ¹, [ℙ¹])` on the family `P1GData2`, with the data `p1bcNodal` on the nodal
charts (`GWMemoir.P1BunC4`; on the covering family of `GWMemoir.P1BunW13` it is `p1bw13Nodal`).

On every nodal chart `Ψ_i` the bundle is `p1bgBundle hO o₀ DB` over a retract `O ⊂ V ⊕ W` with
fibre `L(x) = P_{x₁}(X₀)`, and on `Ψ_sm` it is the trivial bundle `cpB` with fibre `F₀`.  A fibre
chart of `Ψ_i` over its overlap `S = p1g2V D i` with `Ψ_sm` (`P1Bt3Chart`) is given by ambient
fibre maps (`P1Bt5Amb`):

* `A(u) : X₀ → F₀`, `B(u) : F₀ → X₀`, continuous linear for every `u ∈ V ⊕ W`, with
  `P_{u₁} B(u) = B(u)` on `O`, and `B(u) A(u) = 1` on `P_{u₁}(X₀)`, `A(u) B(u) = 1` over `S`;
* near every point of `S`, an open `G₀ ⊂ V ⊕ W` on which `(u, ζ) ↦ A(u) ζ` and `(u, w) ↦ B(u) w`
  are sc-smooth on `G₀ × X`, `G₀ × F` and restrict to sc-smooth maps `A₁`, `B₁` of the
  `[1]`-parts (the double filtration of a strong bundle).

For the actual charts these are the transport of `(0,1)`-forms along the isomorphism of domains
`Θ` which gives the chart map `τ = p1nstTau` into `Ψ_sm`: the hat gluing of a form of
`P_a(X₀)` to the glued domain, its push-forward by `Θ` (the derivative factor of `Θ`) and the
parallel transport `Γ(ξ)⁻¹` to the forms along `u = id`; `B` is the inverse transport followed by
`P_a`.  The section condition is the naturality of `∂̄_J` under `Θ`: `A(x) g_i(x) = g_sm(τ x)`.

## Main results

* `P1Bt5Amb`; **`p1bt5_fibPart`**: the fibre parts `P1BtFibPart (p1bgBundle hO o₀ DB) (cpB Ψ E F)`
  of `p1bt4Fwd τ A` near every point of `S`, over an sc-diffeomorphism `τ : S → τ(S)`;
* `p1bt5_cpLift`: the lift of the trivial bundle is `z, v ↦ (z, (0, v))`;
* `p1bt5Φ`, `p1bt5Φi`: the fibre charts `v ↦ A(x) v`, `w ↦ B(x) w`; `p1bt5_inv₁`, `p1bt5_inv₂`;
* **`p1bt5_mapN`**, **`p1bt5_mapT`**, **`p1bt5_mapC`**: the bundle map `p1bt3Map` of the fibre
  chart `p1bt5Φ A` is `p1bt4Fwd τ A` on `N_{s,j}`, `T_j`, `C_{s,j}`;
* **`p1bt5ChartN`**, **`p1bt5ChartT`**, **`p1bt5ChartC`**: `P1Bt3Chart` from `P1Bt5Amb` over
  `p1g2V D i` and the section condition, the base part from `p1g2_chartTo`;
* `P1Bt5Data`, **`p1bt5Charts`**, **`p1bt5_trans`**: `P1GBTrans` for `p1bcNodal` from the ambient
  fibre maps of all nodal charts, `P1BtZero` and `P1BtOffFib`; `p1bt5_trans_w13` on the
  covering family of `p1bw13Nodal`;
* witnesses: `p1bt5Amb_empty` (zero maps over `S = ∅`), `p1bt5Amb_id` (all fields at once,
  `S = univ`, for the identity family `P_a = 1` and `A = B = 1`), `p1bt5Data_nil` (the family
  with the smooth chart alone).

The maps `A`, `B` of the actual charts and their sc-smoothness are not built here.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. Ambient fibre maps and the fibre parts -/

section Amb

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : ScBanach} {O : Set ((parDom V W) 0)} (hO : IsScRetract (parDom V W) (univ ×ˢ univ) O)
  (o₀ : O) {Φ : P1FibFam V} (DB : P1BgBase O Φ)
  {Cat : GroupoidalCategory.{1}} {Ψ : Cat.Uniformizer} {E F : ScBanach}

variable (O Φ F) in
/-- **Ambient fibre maps over `S ⊂ O`**: `A(u) : X₀ → F₀` and `B(u) : F₀ → X₀`, with
`P_{u₁} B(u) = B(u)` on `O`, inverse to each other on the fibres `P_{x₁}(X₀)` over `S`, and,
near every point of `S`, sc-smooth on `G₀ × X`, `G₀ × F` with sc-smooth restrictions `A₁`, `B₁`
to the `[1]`-parts. -/
structure P1Bt5Amb (S : Set (ULift.{1} O)) where
  A : (parDom V W) 0 → Φ.X 0 →L[ℝ] F 0
  B : (parDom V W) 0 → F 0 →L[ℝ] Φ.X 0
  A₁ : (parDom V W) 0 × Φ.X 1 → F 1
  B₁ : (parDom V W) 0 × F 1 → Φ.X 1
  hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B u w) = B u w
  hBA : ∀ x ∈ S, ∀ ζ, Φ.P x.down.1.1 0 ζ = ζ → B x.down.1 (A x.down.1 ζ) = ζ
  hAB : ∀ x ∈ S, ∀ w, A x.down.1 (B x.down.1 w) = w
  loc : ∀ x ∈ S, ∃ G₀ : Set ((parDom V W) 0), IsOpen G₀ ∧ x.down.1 ∈ G₀ ∧
    IsScSmooth (E := (parDom V W).prod Φ.X) (F := F) (G₀ ×ˢ univ) (fun p => A p.1 p.2) ∧
    IsScSmooth (E := (parDom V W).prod Φ.X.shift) (F := F.shift) (G₀ ×ˢ univ) A₁ ∧
    (∀ u ∈ G₀, ∀ ζ, F.toBase 1 (A₁ (u, ζ)) = A u (Φ.X.toBase 1 ζ)) ∧
    IsScSmooth (E := (parDom V W).prod F) (F := Φ.X) (G₀ ×ˢ univ) (fun p => B p.1 p.2) ∧
    IsScSmooth (E := (parDom V W).prod F.shift) (F := Φ.X.shift) (G₀ ×ˢ univ) B₁ ∧
    (∀ u ∈ G₀, ∀ w, Φ.X.toBase 1 (B₁ (u, w)) = B u (F.toBase 1 w))

/-- **The fibre parts from ambient fibre maps**: over an sc-diffeomorphism `τ : S → τ(S)`, near
every point of `S` the bundle map `p1bt4Fwd τ A` has a fibre part (`P1BtFibPart`) from the nodal
bundle `p1bgBundle` into the trivial bundle `cpB`. -/
theorem p1bt5_fibPart {S : Set (ULift.{1} O)} (H : P1Bt5Amb O Φ F S) {τ : ULift.{1} O → Ψ.O}
    {σ : Ψ.O → ULift.{1} O} (hτ : (saUPolyR hO o₀).IsScDiffeoOn Ψ.P τ σ S (τ '' S)) :
    ∀ x ∈ S, ∃ U : Set (ULift.{1} O), IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧
      P1BtFibPart (p1bgBundle hO o₀ DB) (cpB Ψ E F)
        (p1bt4Fwd Ψ E F τ fun p => H.A p.1 p.2) U (τ '' U) := by
  intro x hx
  obtain ⟨G₀, hG₀, hxG, hA, hA₁, hAA, hB, hB₁, hBB⟩ := H.loc x hx
  have hc : Continuous fun y : ULift.{1} O => (y.down : (parDom V W) 0) :=
    continuous_subtype_val.comp continuous_uliftDown
  set U := S ∩ (fun y : ULift.{1} O => (y.down : (parDom V W) 0)) ⁻¹' G₀
  have hUo : IsOpen U := hτ.isOpen_source.inter (hG₀.preimage hc)
  have hr := hτ.restrict hUo inter_subset_left
  have hr' : (saUPolyR hO o₀).IsScDiffeoOn Ψ.P τ σ U (τ '' U) := by
    rw [hr.image_eq]; exact hr
  refine ⟨U, hUo, ⟨hx, hxG⟩, inter_subset_left, ?_⟩
  exact p1bt4_fibPart hO o₀ DB hr' hG₀ (fun y hy => hy.2) hA hA₁ hAA
    (B := fun p => H.B p.1 p.2) (fun u hu w => H.hBK u hu w) hB hB₁ hBB
    (fun y hy => H.hBA y hy.1) (fun y hy => H.hAB y hy.1)

omit [FiniteDimensional ℝ V] in
/-- **The lift of the trivial bundle**: `lift_z(v) = (z, (0, v))`. -/
theorem p1bt5_cpLift (z : Ψ.O) (v : (cpData Ψ E F).rep.L z) :
    (cpData Ψ E F).lift z v = ⟨(z, (lmPt, v.1.down)), rfl⟩ :=
  (cpData Ψ E F).ext ((cpData Ψ E F).p_lift z v) (by rw [(cpData Ψ E F).ι_lift]; rfl)

variable (Φ) in
/-- **The fibre chart** `v ↦ A(x) v` from `L(x) = P_{x₁}(X₀)` into `F₀`. -/
def p1bt5Φ (A : (parDom V W) 0 → Φ.X 0 →L[ℝ] F 0) (x : ULift.{1} O) :
    p1fLU Φ x.down.1.1 →L[ℝ] cpFF F :=
  ((ContinuousLinearEquiv.ulift.symm : F 0 ≃L[ℝ] cpFF F) : F 0 →L[ℝ] cpFF F).comp
    ((A x.down.1).comp (((ContinuousLinearEquiv.ulift : ULift.{1} (Φ.X 0) ≃L[ℝ] Φ.X 0) :
      ULift.{1} (Φ.X 0) →L[ℝ] Φ.X 0).comp (p1fLU Φ x.down.1.1).subtypeL))

/-- **The inverse fibre chart** `w ↦ B(x) w` from `F₀` into `L(x)`. -/
def p1bt5Φi (B : (parDom V W) 0 → F 0 →L[ℝ] Φ.X 0)
    (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B u w) = B u w) (x : ULift.{1} O) :
    cpFF F →L[ℝ] p1fLU Φ x.down.1.1 :=
  (((ContinuousLinearEquiv.ulift.symm : Φ.X 0 ≃L[ℝ] ULift.{1} (Φ.X 0)) :
      Φ.X 0 →L[ℝ] ULift.{1} (Φ.X 0)).comp ((B x.down.1).comp
      ((ContinuousLinearEquiv.ulift : cpFF F ≃L[ℝ] F 0) : cpFF F →L[ℝ] F 0))).codRestrict _
    fun _ => (p1f_mem_LU Φ).2 (hBK _ x.down.2 _)

lemma p1bt5Φ_apply (A : (parDom V W) 0 → Φ.X 0 →L[ℝ] F 0) (x : ULift.{1} O)
    (v : p1fLU Φ x.down.1.1) : p1bt5Φ Φ A x v = ULift.up (A x.down.1 v.1.down) := rfl

lemma p1bt5Φi_apply (B : (parDom V W) 0 → F 0 →L[ℝ] Φ.X 0)
    (hBK : ∀ u ∈ O, ∀ w, Φ.P u.1 0 (B u w) = B u w) (x : ULift.{1} O) (w : cpFF F) :
    ((p1bt5Φi B hBK x w : p1fLU Φ x.down.1.1) : ULift.{1} (Φ.X 0)) =
      ULift.up (B x.down.1 w.down) := rfl

theorem p1bt5_inv₁ {S : Set (ULift.{1} O)} (H : P1Bt5Amb O Φ F S) {x : ULift.{1} O} (hx : x ∈ S)
    (v : p1fLU Φ x.down.1.1) : p1bt5Φi H.B H.hBK x (p1bt5Φ Φ H.A x v) = v :=
  Subtype.ext (ULift.ext _ _ (H.hBA x hx _ ((p1f_mem_LU Φ).1 v.2)))

theorem p1bt5_inv₂ {S : Set (ULift.{1} O)} (H : P1Bt5Amb O Φ F S) {x : ULift.{1} O} (hx : x ∈ S)
    (w : cpFF F) : p1bt5Φ Φ H.A x (p1bt5Φi H.B H.hBK x w) = w :=
  ULift.ext _ _ (H.hAB x hx _)

/-! ### The hypotheses `P1Bt5Amb` are satisfiable -/

variable (O Φ F) in
/-- **Witness**: the zero maps over `S = ∅`. -/
def p1bt5Amb_empty : P1Bt5Amb O Φ F ∅ where
  A _ := 0
  B _ := 0
  A₁ _ := 0
  B₁ _ := 0
  hBK _ _ _ := map_zero _
  hBA _ h := h.elim
  hAB _ h := h.elim
  loc _ h := h.elim

lemma p1bt5_dom {X : ScBanach} :
    IsScDomain ((parDom V W).prod X) ((univ : Set ((parDom V W) 0)) ×ˢ (univ : Set (X 0))) := by
  rw [univ_prod_univ]
  exact isScDomain_univ _

variable (O) in
/-- **Witness with all fields at once over `S = univ`**: for the identity family `P_a = 1` on
`X`, the maps `A = B = 1` from `X` to `F = X`, with `G₀ = univ`. -/
def p1bt5Amb_id (X : ScBanach) {r : ℝ} (hr : 0 < r) :
    P1Bt5Amb O (p1fFam_id (V := V) X hr) X univ where
  A _ := ContinuousLinearMap.id ℝ _
  B _ := ContinuousLinearMap.id ℝ _
  A₁ p := p.2
  B₁ p := p.2
  hBK _ _ _ := rfl
  hBA _ _ _ _ := rfl
  hAB _ _ _ := rfl
  loc _ _ := ⟨univ, isOpen_univ, mem_univ _,
    ((parDom V W).prodSndOp X).isScSmooth p1bt5_dom,
    ((parDom V W).prodSndOp X.shift).isScSmooth p1bt5_dom, fun _ _ _ => rfl,
    ((parDom V W).prodSndOp X).isScSmooth p1bt5_dom,
    ((parDom V W).prodSndOp X.shift).isScSmooth p1bt5_dom, fun _ _ _ => rfl⟩

end Amb

/-! ## 2. The fibre charts of `N_{s,j}`, `T_j`, `C_{s,j}` -/

open GroupoidalCategory.BasicConstruction GCT.VectorBundle.StrongPolyfoldBundleConstruction

section Charts

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  {CF : P1GBCFit D} {In : P1G2TransIn D} {h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In)}
  {hzN : P1GBNZeros NF In h322} {hzT : P1GBTZeros TF In h322} {hzC : P1GBCZeros CF In h322}

set_option hygiene false in
local notation "NB" => p1bcNodal TF CF In h322 NF hzN hzT hzC
set_option hygiene false in
local notation "FS" => s2FibSc jStd D.hAs D.δs D.h0s D.hmonos
set_option hygiene false in
local notation "ES" => p1SmX D.hAs D.δs D.h0s D.hmonos
set_option hygiene false in
local notation "ΨS" => (p1gbΨ D In h322 .sm).toUniformizer
set_option hygiene false in
local notation "ΦN" => p1gtFam p1gb8ℓ p1gb8ℓ_norm (p1b3Fam NF.C)
set_option hygiene false in
local notation "HON" => p1n_isScRetract D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
  isCutoff_stdCutoff (D.rN s j)
set_option hygiene false in
local notation "O0N" => p1NO0 D.hA D.CT.δ D.CT.h0 D.CT.hmono D.hDN D.hG D.hσ D.CT.hδ0
  isCutoff_stdCutoff (D.hRN s j).pos
set_option hygiene false in
local notation "ΦT" => p1bcTFam D.CT
set_option hygiene false in
local notation "OT" => p1t1O D.CT isCutoff_stdCutoff (D.ΛT j) (D.κT j) (D.rT j) (D.ρT j)
set_option hygiene false in
local notation "HOT" => p1t1_isScRetract D.CT isCutoff_stdCutoff (D.hΛo j) (D.κT j) (D.rT j)
  (D.ρT j)
set_option hygiene false in
local notation "O0T" => p1t1O0 D.CT isCutoff_stdCutoff (D.hκT j) (D.hRT j).pos (D.hρT j)
set_option hygiene false in
local notation "ΦC" => p1gtFam p1bcℓ p1bcℓ_norm (p1b3Fam D.CC)
set_option hygiene false in
local notation "OC" => p1cuO D.CC isCutoff_stdCutoff (D.rC s j)
set_option hygiene false in
local notation "HOC" => p1cu_isScRetract D.CC isCutoff_stdCutoff (D.rC s j)
set_option hygiene false in
local notation "O0C" => p1cuO0 D.CC isCutoff_stdCutoff (D.hRC s j).pos

/-- **The bundle map of the fibre chart `p1bt5Φ A` of `N_{s,j}`** is `p1bt4Fwd τ A`. -/
theorem p1bt5_mapN (s : Fin 3) (j : Fin nN) (A : _ → (ΦN).X 0 →L[ℝ] (FS) 0) :
    p1bt3Map NB (.N s j) (p1bt5Φ ΦN A) =
      p1bt4Fwd (ΨS) (ES) (FS) (p1bt3Tau (.N s j)) fun p => A p.1 p.2 := by
  funext k
  exact p1bt5_cpLift _ _

/-- **The bundle map of the fibre chart `p1bt5Φ A` of `T_j`** is `p1bt4Fwd τ A`. -/
theorem p1bt5_mapT (j : Fin nT) (A : _ → (ΦT).X 0 →L[ℝ] (FS) 0) :
    p1bt3Map NB (.T j) (p1bt5Φ ΦT A) =
      p1bt4Fwd (ΨS) (ES) (FS) (p1bt3Tau (.T j)) fun p => A p.1 p.2 := by
  funext k
  exact p1bt5_cpLift _ _

/-- **The bundle map of the fibre chart `p1bt5Φ A` of `C_{s,j}`** is `p1bt4Fwd τ A`. -/
theorem p1bt5_mapC (s : Fin 3) (j : Fin nC) (A : _ → (ΦC).X 0 →L[ℝ] (FS) 0) :
    p1bt3Map NB (.C s j) (p1bt5Φ ΦC A) =
      p1bt4Fwd (ΨS) (ES) (FS) (p1bt3Tau (.C s j)) fun p => A p.1 p.2 := by
  funext k
  exact p1bt5_cpLift _ _

/-- **The fibre chart of `N_{s,j}`** (`P1Bt3Chart`) from ambient fibre maps over the overlap
`p1g2V D (N s j)` carrying the section `f′ ∘ L` (`p1gb10G`) to the section of `Ψ_sm` at `τ x`. -/
def p1bt5ChartN (s : Fin 3) (j : Fin nN)
    (H : P1Bt5Amb (p1gb10O D s j) (ΦN) (FS) (p1g2V D (.N s j)))
    (hsec : ∀ x ∈ p1g2V D (.N s j), H.A x.down.1 (p1gb10G NF x.down.1) =
      ((p1gbGsm D In h322 (p1bt3Tau (.N s j) x)).1).down) :
    P1Bt3Chart NB (.N s j) where
  Φ := p1bt5Φ ΦN H.A
  Φi := p1bt5Φi H.B H.hBK
  inv₁ _ hx v := p1bt5_inv₁ H hx v
  inv₂ _ hx w := p1bt5_inv₂ H hx w
  sec x hx := ULift.ext _ _ (hsec x hx)
  fib x hx := by
    obtain ⟨σ, Hc⟩ := p1g2_chartTo D In (.N s j) (by simp)
    rw [p1bt5_mapN]
    exact p1bt5_fibPart HON O0N (p1gb10DB NF s j) H Hc.diffeo x hx

/-- **The fibre chart of `T_j`** from ambient fibre maps over the overlap `p1g2V D (T j)`. -/
def p1bt5ChartT (j : Fin nT) (H : P1Bt5Amb (OT) (ΦT) (FS) (p1g2V D (.T j)))
    (hsec : ∀ x ∈ p1g2V D (.T j),
      H.A x.down.1 (p1bcTG D.CT ntNodeDiscs_centre2 (fun _ => ntcE D.CT) x.down.1) =
        ((p1gbGsm D In h322 (p1bt3Tau (.T j) x)).1).down) :
    P1Bt3Chart NB (.T j) where
  Φ := p1bt5Φ ΦT H.A
  Φi := p1bt5Φi H.B H.hBK
  inv₁ _ hx v := p1bt5_inv₁ H hx v
  inv₂ _ hx w := p1bt5_inv₂ H hx w
  sec x hx := ULift.ext _ _ (hsec x hx)
  fib x hx := by
    obtain ⟨σ, Hc⟩ := p1g2_chartTo D In (.T j) (by simp)
    rw [p1bt5_mapT]
    exact p1bt5_fibPart HOT O0T (p1bcTDBj TF j) H Hc.diffeo x hx

/-- **The fibre chart of `C_{s,j}`** from ambient fibre maps over the overlap
`p1g2V D (C s j)`. -/
def p1bt5ChartC (s : Fin 3) (j : Fin nC) (H : P1Bt5Amb (OC) (ΦC) (FS) (p1g2V D (.C s j)))
    (hsec : ∀ x ∈ p1g2V D (.C s j),
      H.A x.down.1 (p1bcCG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) x.down.1) =
        ((p1gbGsm D In h322 (p1bt3Tau (.C s j) x)).1).down) :
    P1Bt3Chart NB (.C s j) where
  Φ := p1bt5Φ ΦC H.A
  Φi := p1bt5Φi H.B H.hBK
  inv₁ _ hx v := p1bt5_inv₁ H hx v
  inv₂ _ hx w := p1bt5_inv₂ H hx w
  sec x hx := ULift.ext _ _ (hsec x hx)
  fib x hx := by
    obtain ⟨σ, Hc⟩ := p1g2_chartTo D In (.C s j) (by simp)
    rw [p1bt5_mapC]
    exact p1bt5_fibPart HOC O0C (p1bcCDBj CF s j) H Hc.diffeo x hx

variable (NF In h322) in
/-- **The ambient fibre maps of all nodal charts**, over their overlaps with `Ψ_sm`, with the
section conditions. -/
structure P1Bt5Data where
  HN : ∀ s j, P1Bt5Amb (p1gb10O D s j) (ΦN) (FS) (p1g2V D (.N s j))
  secN : ∀ s j, ∀ x ∈ p1g2V D (.N s j), (HN s j).A x.down.1 (p1gb10G NF x.down.1) =
    ((p1gbGsm D In h322 (p1bt3Tau (.N s j) x)).1).down
  HT : ∀ j, P1Bt5Amb (OT) (ΦT) (FS) (p1g2V D (.T j))
  secT : ∀ j, ∀ x ∈ p1g2V D (.T j),
    (HT j).A x.down.1 (p1bcTG D.CT ntNodeDiscs_centre2 (fun _ => ntcE D.CT) x.down.1) =
      ((p1gbGsm D In h322 (p1bt3Tau (.T j) x)).1).down
  HC : ∀ s j, P1Bt5Amb (OC) (ΦC) (FS) (p1g2V D (.C s j))
  secC : ∀ s j, ∀ x ∈ p1g2V D (.C s j),
    (HC s j).A x.down.1 (p1bcCG D.CC ntNodeDiscs_centre3 (fun _ => ntcE D.CC) x.down.1) =
      ((p1gbGsm D In h322 (p1bt3Tau (.C s j) x)).1).down

/-- **The fibre charts of all nodal charts** (`P1Bt3Chart`) from `P1Bt5Data`. -/
def p1bt5Charts (H : P1Bt5Data NF In h322) : ∀ i, i ≠ .sm → P1Bt3Chart NB i
  | .sm, h => absurd rfl h
  | .N s j, _ => p1bt5ChartN s j (H.HN s j) (H.secN s j)
  | .T j, _ => p1bt5ChartT j (H.HT j) (H.secT j)
  | .C s j, _ => p1bt5ChartC s j (H.HC s j) (H.secC s j)

/-- **The bundle transitions `P1GBTrans` for `p1bcNodal`** from the ambient fibre maps of all
nodal charts (`P1Bt5Data`), the coordinates at the nodal objects (`P1BtZero`) and the fibre
parts off the overlap (`P1BtOffFib`). -/
theorem p1bt5_trans {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB NB i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (p1gbAllB NB i).rep.L x}
    (H : P1Bt5Data NF In h322)
    (HZ : P1BtZero D In h322 (p1gbAllB NB) (p1gbAllG NB) T Ti)
    (HO : P1BtOffFib D In h322 (p1gbAllB NB) (p1bt3Φ (p1bt5Charts H)) (p1bt3Φi (p1bt5Charts H))
      T Ti) :
    P1GBTrans D In h322 (p1gbAllB NB) (p1gbAllG NB) :=
  p1bt3_trans (p1bt5Charts H) HZ HO

end Charts

/-! ## 3. On the covering family of `p1bw13Nodal` -/

section W13

variable {nN nT nC : ℕ} {D : P1GData2 nN nT nC} {NF : P1GBNFit D} {TF : P1GBTFit D}
  (CF : P1GBCFit D) (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hrN : ∀ s j, D.rN s j ≤ p1bzRadF NF) (hrT : ∀ j, D.rT j ≤ p1bwTRad TF)
  (hrC : ∀ s j, D.rC s j ≤ p1bw12Rad D)

set_option hygiene false in
local notation "NW" => p1bw13Nodal CF In h322 hrN hrT hrC
set_option hygiene false in
local notation "CW" => p1bt5Charts (TF := TF) (CF := CF) (hzN := p1bz6_zeros In h322 hrN)
  (hzT := p1bwT_zeros In h322 hrT) (hzC := p1bw13_zeros CF In h322 hrC) H

/-- **`P1GBTrans` for the data `p1bw13Nodal` of the covering family** from the ambient fibre maps
of all nodal charts, `P1BtZero` and `P1BtOffFib`. -/
theorem p1bt5_trans_w13 {X : Type 1} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {T : ∀ i (x : (p1gbΨ D In h322 i).O), (p1gbAllB NW i).rep.L x →L[ℝ] X}
    {Ti : ∀ i (x : (p1gbΨ D In h322 i).O), X →L[ℝ] (p1gbAllB NW i).rep.L x}
    (H : P1Bt5Data NF In h322)
    (HZ : P1BtZero D In h322 (p1gbAllB NW) (p1gbAllG NW) T Ti)
    (HO : P1BtOffFib D In h322 (p1gbAllB NW) (p1bt3Φ (CW)) (p1bt3Φi (CW)) T Ti) :
    P1GBTrans D In h322 (p1gbAllB NW) (p1gbAllG NW) :=
  p1bt5_trans H HZ HO

end W13

/-! ## 4. Witness -/

section Witness

variable (D : P1GData2 0 0 0) (NF : P1GBNFit D) (TF : P1GBTFit D) (CF : P1GBCFit D)
  (In : P1G2TransIn D) (h322 : Theorem_3_22 (p1g2UC D) (p1g2TD D In))
  (hzN : P1GBNZeros NF In h322) (hzT : P1GBTZeros TF In h322) (hzC : P1GBCZeros CF In h322)

/-- **`P1Bt5Data` is satisfiable**: on the family with the smooth chart alone there is no nodal
chart. -/
def p1bt5Data_nil : P1Bt5Data NF In h322 where
  HN _ j := j.elim0
  secN _ j := j.elim0
  HT j := j.elim0
  secT j := j.elim0
  HC _ j := j.elim0
  secC _ j := j.elim0

end Witness

end GWMemoir
