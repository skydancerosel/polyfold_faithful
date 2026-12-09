import GWMemoir.Torus4ZG1

/-!
# The hat gluing of forms on `12 | 34`, II: the inverse family from the forward one

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 51–52), §2.6 (Theorem 2.55, p. 56), §3.3 (Lemma 3.17, pp. 72–74) and §4.3 ((4.18), p. 116).

`T4zrHatC` asks for two families, `Ĝ(a) : F(c₀) → F₀` (the hat gluing `⊕̂_a` of forms read on `S²`)
and `Ĝ'(a) : F₀ → F(c₀)` (its inverse on `{ρ_a ξ = ξ}`).  Here the inverse family is built from
the forward one and from the map-level families, which are proved (`T4nInvFam`, `t4k_invFam`):

  `Ĝ'(a) = ρ_a ∘ To_j ∘ (D + K_a) ∘ π_a Γ(a) ∘ R`,

with `R` an sc-operator right inverse of `D` on `S²` (`t4zg_exists_rinvS`), `π_a Γ(a)` the
right inverse of the gluing of maps (`t4nPi`), `D + K_a` the filled section without its factor
`1 + (1 - π̂_a)` (which `ρ_a` does not see, `t4zg_rho_glue`), and `ρ_a` the projection of the
fibre (`t4zg_rho_isScFam`).  The forward family is the remaining input:

* `T4zgFwdC`: a family `Ĝ(a)` with
  - `Ĝ(a) To_j T_a(η) = D x` whenever `x` has the section `e + ⊕_a η ∘ M_{c(a)}⁻¹`, `e ∈ E`
    (the equation (4.18) read on `S²`, `T_a` the filled section of the chart `j`);
  - `Ĝ(a) ρ_a = Ĝ(a)` (`⊕̂_a π̂_a = ⊕̂_a`) and `Ĝ(a)` injective on `{ρ_a ξ = ξ}`;
  - the class `IsScFam n` for every `n` near every `a ≠ 0` of the charts;
  it is the form counterpart of `T4nFwdFam`, read on `S²` through `Ψ_a⁻¹`.
* **`t4zg_hatC`**: `T4zgFwdC` and `0 < δ₀` give `T4zrHatC` with the same `Ĝ`.
* `t4zg_fwdC_witness`: `T4zgFwdC` holds on the family without nodal charts.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle Polyfold.StrongPolyfoldBundle
open Polyfold.PolyfoldClass GroupoidalCategory.BasicConstruction
open GCT.VectorBundle.StrongPolyfoldBundleConstruction GWMemoir.Neck
open Neck (isCutoff_stdCutoff)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## 1. The forward family -/

section Fwd

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

set_option quotPrecheck false in
/-- The filled section `T_a` of the chart `j`. -/
local notation "TA" j => glueFam (torus4NodeJ J₀ hsq) (t4zFam L c₀ qs j).hsm
  (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (t4zFam L c₀ qs j).hG

variable (Ĝ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos))

/-- **The hat gluing of forms on `12 | 34` read on `S²`, forward direction**: a family
`Ĝ(a) : F(c₀) → F₀` with, at the parameters `a ≠ 0` of the points of the nodal charts,
* `Ĝ(a) To_j T_a(η) = D x` for every `η` of the chart `j` representing a continuous section with
  matching nodal values and every `x ∈ E₀` with section `e + ⊕_a η ∘ M_{c(a)}⁻¹`
  (`nodeSec_G a η ∘ M_{c(a)}⁻¹`), `e ∈ E`: the equation (4.18), `⊕̂_a T_a η = ½ ∂̄ ⊕_a η`, read
  on `S²`;
* `Ĝ(a) ρ_a = Ĝ(a)` and `Ĝ(a) ξ = 0 → ξ = 0` on `{ρ_a ξ = ξ}`: `ker ⊕̂_a = ker ρ_a`;
* near every such `a`, an open set of such parameters on which `Ĝ` is in the class `IsScFam n`
  for every `n`. -/
def T4zgFwdC : Prop :=
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 →
    ∀ (η : (t4zSE L hsq (t4zFam L c₀ qs j)) 0) (ηf : Section E twoSpheres) (e : E)
      (x : (secSc As δs h0s hmonos) 0), IsRep ηf η.1 → Continuous ηf →
      IsMatchingSection twoSpheres ηf →
      torusEta x = (fun y => e + nodeSec_G Neck.stdCutoff p.1.1 ηf
        (nodeSa_mobInv (nodeSa_c p.1.1) y)) →
      Ĝ p.1.1 0 (t4zhTo L hsq c₀ (qs j) 0 ((TA j) p.1.1 0 η)) =
        crSc (torusJ L J₀ hsq) Gs δs h0s hmonos 0 x) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 → ∀ ξ,
    Ĝ p.1.1 0 (t4zhRho L hsq c₀ 0 p.1.1 ξ) = Ĝ p.1.1 0 ξ) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 → ∀ ξ,
    t4zhRho L hsq c₀ 0 p.1.1 ξ = ξ → Ĝ p.1.1 0 ξ = 0 → ξ = 0) ∧
  (∀ j (p : t4gOQ L hsq (t4zFam L c₀ qs j)), p.1.1 ≠ 0 →
    ∃ B : Set ℂ, IsOpen B ∧ p.1.1 ∈ B ∧
      (∀ a ∈ B, ∃ y : t4gOQ L hsq (t4zFam L c₀ qs j), y.1.1 = a ∧ a ≠ 0) ∧
      ∀ n, IsScFam n ℂ _ _ B Ĝ)

end Fwd

/-! ## 2. The inverse family of one chart -/

section Inv

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {q' : TorusQ L} {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {Gs : GlueData As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L}
  {qs : Fin N → TorusQ L}

local notation "E₀" => secSc As δs h0s hmonos
local notation "F₀" => t4zkFS L hsq As δs h0s hmonos
local notation "c" => t4zFam L c₀ qs
set_option quotPrecheck false in
local notation "BL" j => blocks (t4zFam L c₀ qs j).A nodeWeights nodeWeights_spec.1.le
  nodeWeights_spec.2.1
set_option quotPrecheck false in
local notation "TA" j => glueFam (torus4NodeJ J₀ hsq) (t4zFam L c₀ qs j).hsm
  (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (t4zFam L c₀ qs j).hG
set_option quotPrecheck false in
local notation "DK" j => crScN (torus4NodeJ J₀ hsq) (t4zFam L c₀ qs j).hsm
  (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (t4zFam L c₀ qs j).hG
set_option quotPrecheck false in
local notation "KK" j => t4zgK (torus4NodeJ J₀ hsq) (t4zFam L c₀ qs j).hsm
  (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (t4zFam L c₀ qs j).hG
set_option quotPrecheck false in
local notation "RHO" => saFOp (torus4NodeJ J₀ hsq) c₀.hsm c₀.G nodeWeights
  nodeWeights_spec.1.le nodeWeights_spec.2.1 c₀.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c₀.hG

variable (L hsq c₀ qs) in
/-- **The inverse family of the chart `j`**:
`Ĝ'_j(a) = ρ_a ∘ To_j ∘ (D + K_a) ∘ π_a Γ(a) ∘ R`. -/
def t4zgInvOp (j : Fin N) (Rf : ℂ → ScOperator (E₀) (BL j)) (R : ScOperator (F₀) (E₀)) (a : ℂ) :
    ScOperator (F₀) (t4zfSF L hsq c₀) :=
  (RHO a).comp ((t4zhTo L hsq c₀ (qs j)).comp
    (((DK j) + (KK j) a).comp ((t4nPi J₀ hsq c j Rf a).comp R)))

/-- The parameter of a point of a nodal chart lies in `a₁`. -/
lemma t4zg_pt_lt {j : Fin N} (p : t4gOQ L hsq (c j)) : ‖p.1.1‖ < saA1 (c j).hG := p.2.1.1

/-- The representation of `π_a Γ(a) x`: a continuous section with matching nodal values whose
glued map, after `M_{c(a)}⁻¹`, is the section of `x`. -/
lemma t4zg_pi_rep {j : Fin N} {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL j)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    {a : ℂ} (ha : a ∈ B) (x : (E₀) 0) :
    ∃ η : Section E twoSpheres, IsRep η (t4nPi J₀ hsq c j Rf a 0 x).1 ∧ Continuous η ∧
      IsMatchingSection twoSpheres η ∧
        torusEta x = fun y => (0 : E) + nodeSec_G Neck.stdCutoff a η
          (nodeSa_mobInv (nodeSa_c a) y) := by
  obtain ⟨ha0, haA⟩ := hB a ha
  have ha2 := saA1_half (c j).hG haA
  obtain ⟨η, hr, hc, hm, hG⟩ := hrep a ha x
  obtain ⟨-, -, hc', hm', hr', hg'⟩ := t4mBlk_spec Neck.isCutoff_stdCutoff ha0 ha2 (c j).hA
    (c j).h1 _ (t4m5_G_hloc Neck.isCutoff_stdCutoff ha0 (c j).hA (ha := ha2) hc hr)
  refine ⟨_, ?_, hc', hm', ?_⟩
  · rw [t4n_pi_val hB hrep ha, t4m5_inv_eq Neck.isCutoff_stdCutoff ha0 (c j).hA (c j).h1
      (c j).hG haA hc hm hr]
    exact hr'
  · rw [← hG, hg']
    funext y
    rw [zero_add]

variable {Ĝ : ℂ → ScOperator (t4zfSF L hsq c₀) (t4zkFS L hsq As δs h0s hmonos)}

/-- **The forward family undoes the inverse family**: `Ĝ(a) Ĝ'_j(a) w = w`, and `Ĝ'_j(a) w` is
fixed by `ρ_a`. -/
theorem t4zg_fwd_inv (HF : T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ) {j : Fin N}
    {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL j)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    {R : ScOperator (F₀) (E₀)} (hR : ∀ m y, crSc (torusJ L J₀ hsq) Gs δs h0s hmonos m (R m y) = y)
    (p : t4gOQ L hsq (c j)) (hp : p.1.1 ≠ 0) (hpB : p.1.1 ∈ B) (w : (F₀) 0) :
    Ĝ p.1.1 0 (t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 w) = w ∧
      t4zhRho L hsq c₀ 0 p.1.1 (t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 w) =
        t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 w := by
  obtain ⟨H1, H2, -, -⟩ := HF
  set a := p.1.1 with ha
  set x := R 0 w
  set h := t4nPi J₀ hsq c j Rf a 0 x
  have hsmall : GlueSmall (c j).hG a := t4zg_glueSmall (c j).hG hp (t4zg_pt_lt p)
  obtain ⟨η, hr, hc, hm, hx⟩ := t4zg_pi_rep (J₀ := J₀) (hsq := hsq) hB hrep hpB x
  have hv : t4zgInvOp L hsq c₀ qs j Rf R a 0 w =
      t4zhRho L hsq c₀ 0 a (t4zhTo L hsq c₀ (qs j) 0 (((DK j) + (KK j) a) 0 h)) := rfl
  refine ⟨?_, ?_⟩
  · have e1 := t4zh_rho_to L hsq c₀ (qs j) 0 a (((DK j) + (KK j) a) 0 h)
    have e2 := t4zh_rho_to L hsq c₀ (qs j) 0 a ((TA j) a 0 h)
    have e3 : t4zhRho L hsq (c₀.t4zMove L (qs j)) 0 a (((DK j) + (KK j) a) 0 h) =
        t4zhRho L hsq (c₀.t4zMove L (qs j)) 0 a ((TA j) a 0 h) :=
      (t4zg_rho_glue _ _ _ _ _ _ _ _ _ _ hsmall h).symm
    rw [hv, ← e1, e3, e2, H2 j p hp, H1 j p hp h η 0 x hr hc hm hx, hR]
  · rw [hv]
    exact saFLvl_idem _ _ _ _ _ _ _ _ _ _ 0 a _

/-- **The inverse identities at a point of the chart `j`**. -/
theorem t4zg_inv_ids (HF : T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ) {j : Fin N}
    {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL j)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    {R : ScOperator (F₀) (E₀)} (hR : ∀ m y, crSc (torusJ L J₀ hsq) Gs δs h0s hmonos m (R m y) = y)
    (p : t4gOQ L hsq (c j)) (hp : p.1.1 ≠ 0) (hpB : p.1.1 ∈ B) :
    (∀ ξ, t4zhRho L hsq c₀ 0 p.1.1 ξ = ξ →
      t4zhRho L hsq c₀ 0 p.1.1 (t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 (Ĝ p.1.1 0 ξ)) = ξ) ∧
    (∀ w, Ĝ p.1.1 0 (t4zhRho L hsq c₀ 0 p.1.1 (t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 w)) = w) := by
  have H3 := HF.2.2.1
  refine ⟨fun ξ hξ => ?_, fun w => ?_⟩
  · obtain ⟨h1, h2⟩ := t4zg_fwd_inv HF hB hrep hR p hp hpB (Ĝ p.1.1 0 ξ)
    rw [h2]
    have hd : t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 (Ĝ p.1.1 0 ξ) - ξ = 0 := by
      refine H3 j p hp _ ?_ ?_
      · rw [map_sub, h2, hξ]
      · rw [map_sub, h1, sub_self]
    exact sub_eq_zero.1 hd
  · obtain ⟨h1, h2⟩ := t4zg_fwd_inv HF hB hrep hR p hp hpB w
    rw [h2, h1]

/-- **The inverse families of two charts agree** at a common parameter. -/
theorem t4zg_inv_eq (HF : T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs Ĝ)
    {R : ScOperator (F₀) (E₀)} (hR : ∀ m y, crSc (torusJ L J₀ hsq) Gs δs h0s hmonos m (R m y) = y)
    {j₁ j₂ : Fin N} {B₁ B₂ : Set ℂ} {Rf₁ : ℂ → ScOperator (E₀) (BL j₁)}
    {Rf₂ : ℂ → ScOperator (E₀) (BL j₂)}
    (hB₁ : ∀ a ∈ B₁, a ≠ 0 ∧ ‖a‖ < saA1 (c j₁).hG) (hrep₁ : T4nInvRep As δs h0s hmonos c j₁ B₁ Rf₁)
    (hB₂ : ∀ a ∈ B₂, a ≠ 0 ∧ ‖a‖ < saA1 (c j₂).hG) (hrep₂ : T4nInvRep As δs h0s hmonos c j₂ B₂ Rf₂)
    (p₁ : t4gOQ L hsq (c j₁)) (p₂ : t4gOQ L hsq (c j₂)) (h12 : p₁.1.1 = p₂.1.1) (hp : p₁.1.1 ≠ 0)
    (hp₁ : p₁.1.1 ∈ B₁) (hp₂ : p₂.1.1 ∈ B₂) :
    t4zgInvOp L hsq c₀ qs j₁ Rf₁ R p₁.1.1 = t4zgInvOp L hsq c₀ qs j₂ Rf₂ R p₂.1.1 := by
  refine t4zg_ext fun w => ?_
  obtain ⟨g1, r1⟩ := t4zg_fwd_inv HF hB₁ hrep₁ hR p₁ hp hp₁ w
  obtain ⟨g2, r2⟩ := t4zg_fwd_inv HF hB₂ hrep₂ hR p₂ (h12 ▸ hp) hp₂ w
  rw [← h12] at g2 r2
  have hd : t4zgInvOp L hsq c₀ qs j₁ Rf₁ R p₁.1.1 0 w -
      t4zgInvOp L hsq c₀ qs j₂ Rf₂ R p₁.1.1 0 w = 0 := by
    refine HF.2.2.1 j₁ p₁ hp _ ?_ ?_
    · rw [map_sub, r1, r2]
    · rw [map_sub, g1, g2, sub_self]
  rw [← h12]
  exact sub_eq_zero.1 hd

/-- **The inverse family of the chart `j` is in the class `IsScFam n`** on every open set of
parameters of the map-level right inverse. -/
theorem t4zgInvOp_isScFam {j : Fin N} {B : Set ℂ} (hBo : IsOpen B) {Rf : ℂ → ScOperator (E₀) (BL j)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hΓ : ∀ n, IsScFam n ℂ (E₀) (BL j) B Rf)
    (hrep : T4nInvRep As δs h0s hmonos c j B Rf) (R : ScOperator (F₀) (E₀)) (n : ℕ) :
    IsScFam n ℂ (F₀) (t4zfSF L hsq c₀) B (t4zgInvOp L hsq c₀ qs j Rf R) := by
  have hBA : ∀ a ∈ B, ‖a‖ < glA0 c₀.hG := fun a ha =>
    lt_of_lt_of_le (hB a ha).2 (t4zg_saA1_le (c j).hG)
  have hB2 : B ⊆ ballπ (ContinuousLinearMap.id ℝ ℂ) := fun a ha =>
    saA1_half (c j).hG (hB a ha).2
  have hρ := t4zg_rho_isScFam (torus4NodeJ J₀ hsq) c₀.hsm c₀.G nodeWeights nodeWeights_spec.1.le
    nodeWeights_spec.2.1 c₀.hA nodeWeights_spec.2.2 nodeWeights_spec.1 c₀.hG hBo hBA n
  have hK := ((isScFam_const n B (DK j)).add ((t4zgK_isScFam (torus4NodeJ J₀ hsq) (c j).hsm
    (c j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1 (c j).hA nodeWeights_spec.2.2
    nodeWeights_spec.1 (c j).hG n).mono hB2))
  have hπ := t4nPi_isScFam (J₀ := J₀) (hsq := hsq) hBo hB hΓ hrep n
  exact IsScFam.comp hBo hρ (IsScFam.comp hBo (isScFam_const n B _)
    (IsScFam.comp hBo hK (IsScFam.comp hBo hπ (isScFam_const n B R))))

end Inv

end GWMemoir
