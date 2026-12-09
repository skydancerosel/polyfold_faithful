import GWMemoir.Torus4ZW2

/-!
# The hat gluing of forms on `12 | 34` read on `S²`, III: the forward family `T4zgFwdC`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (the hat gluing
`⊕̂_a`, pp. 49–52), §2.6 (Theorem 2.55, p. 56) and §4.3 ((4.18), p. 116).

The local families of `GWMemoir.Torus4ZW2` are glued over `0 < |a| < 1/2` (`zr_glue`): the
property `ZwHatRep a` (the operator maps the representatives of an anti-linear `ν` to those of
`⊕̂_a ν` read on `S²`) determines an operator on the fibre, whose representatives of forms are
dense.  The result `t4zwG` is a family in the class `IsScFam n` near every such `a`.

The clauses (4.18), `Ĝ(a) ρ_a = Ĝ(a)` and `ker Ĝ(a) ∩ {ρ_a ξ = ξ} = 0` of `T4zgFwdC` are read off
from statements about the hat gluing of single anti-linear forms at the parameters of the charts
(`T4zwPt`):
* (R1) for `η` as in (4.18), an anti-linear `ν` represented by `To_j T_a η` with `⊕̂_a ν`
  represented by `D x`: the equation (4.18), `⊕̂_a T_a η = ½ ∂̄ ⊕_a η`, for forms;
* (R2) `ρ_a` of the representative of an anti-linear `ν` represents an anti-linear `ν'` with
  `⊕̂_a ν' = ⊕̂_a ν` on representatives: `⊕̂_a π̂_a = ⊕̂_a`;
* (R3) a representative of an anti-linear `ν`, invariant under `ρ_a`, with `⊕̂_a ν = 0`, is `0`:
  `ker ⊕̂_a ∩ im π̂_a = 0`.
For (R3) the representatives of forms are dense and the inverse family of `GWMemoir.Torus4ZG2`
carries it to the whole fibre.

* **`t4zw_fwdC`**: `T4zwTransOut`, `T4zwPt` and `0 < δ₀` give `T4zgFwdC` for `t4zwG`.
* `t4zwPt_witness`: `T4zwPt` holds on the family without nodal charts.
* **`memoir_theorem_1_12_torus4_zw`**: `memoir_theorem_1_12_torus4_zg` without `T4zgFwdC`.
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

/-! ## 1. Linearity of the hat gluing of forms -/

section Lin

lemma zwPull_sub (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (ξ η : Form E sphere3) :
    zwPull N (ξ - η) = zwPull N ξ - zwPull N η := by
  funext y
  refine ContinuousLinearMap.ext fun v => ?_
  rfl

lemma zwM_sub (g : S2 → ℝ) (ξ η : Form E sphere3) : zwM g (ξ - η) = zwM g ξ - zwM g η := by
  funext y
  change g y • (ξ y - η y) = g y • ξ y - g y • η y
  rw [smul_sub]

/-- **`⊕̂_a` is linear.** -/
lemma zwHat_sub (a : ℂ) (ν ν' : Form E twoSpheres) :
    zwHat a (ν - ν') = zwHat a ν - zwHat a ν' := by
  rw [zwHat, zwHat, zwHat, zwSide_sub, zwSide_sub, zwPull_sub (t4kI a), zwM_sub, zwM_sub,
    ← add_sub_add_comm, zwPull_sub]

end Lin

/-! ## 2. The glued family -/

section Glob

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)

local notation "F₀" => t4zkFS L hsq As δs h0s hmonos
local notation "SF" => t4zfSF L hsq c₀

variable {L hsq As δs h0s hmonos c₀} in
/-- **`ZwHatRep a` determines the operator**: the representatives of forms are dense in the
fibre. -/
lemma zw_hatRep_unique {a : ℂ} {T T' : ScOperator (SF) (F₀)}
    (hT : ZwHatRep L hsq As δs h0s hmonos c₀ a T) (hT' : ZwHatRep L hsq As δs h0s hmonos c₀ a T') :
    T = T' := by
  refine zr_fib_ext (J := torus4NodeJ J₀ hsq) fun x hx => ?_
  obtain ⟨ν, hν, hr⟩ := hx
  exact Subtype.ext (IsFormRep.unique (hT ν x hν hr) (hT' ν x hν hr))

/-- **The glued forward family**: `ZwHatRep a` at every `0 < |a| < 1/2`, and the class
`IsScFam n` for every `n` near every such `a`. -/
theorem zw_exists_glob (HT : T4zwTransOut L hsq As δs h0s hmonos c₀) :
    ∃ G : ℂ → ScOperator (SF) (F₀), (∀ a ∈ t4kΛ, ZwHatRep L hsq As δs h0s hmonos c₀ a (G a)) ∧
      ∀ a₀ ∈ t4kΛ, ∃ B : Set ℂ, IsOpen B ∧ a₀ ∈ B ∧ B ⊆ t4kΛ ∧
        ∀ n, IsScFam n ℂ (SF) (F₀) B G :=
  zr_glue (fun a T => ZwHatRep L hsq As δs h0s hmonos c₀ a T)
    (fun _ _ _ _ hT hT' => zw_hatRep_unique hT hT')
    (fun _ h => zw_fwd_loc L hsq As δs h0s hmonos c₀ HT h)

/-- **The hat gluing of forms read on `S²`**, the glued family of `zw_exists_glob`. -/
def t4zwG (HT : T4zwTransOut L hsq As δs h0s hmonos c₀) : ℂ → ScOperator (SF) (F₀) :=
  (zw_exists_glob L hsq As δs h0s hmonos c₀ HT).choose

end Glob

/-! ## 3. The statements at the parameters of the charts -/

section Pt

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "SF" => t4zfSF L hsq c₀
local notation "c" => t4zFam L c₀ qs
set_option quotPrecheck false in
local notation "TA" j => glueFam (torus4NodeJ J₀ hsq) (t4zFam L c₀ qs j).hsm
  (t4zFam L c₀ qs j).G nodeWeights nodeWeights_spec.1.le nodeWeights_spec.2.1
  (t4zFam L c₀ qs j).hA nodeWeights_spec.2.2 nodeWeights_spec.1 (t4zFam L c₀ qs j).hG
set_option quotPrecheck false in
local notation "AO" ν => IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres
  (fun _ => nodeQ_c (E := E) c₀.q) ν

/-- **The hat gluing of single forms at the parameters `a ≠ 0` of the charts**:
* (R1) the equation (4.18) for forms: for `η` of the chart `j` representing a continuous section
  with matching nodal values and `x ∈ E₀` with section `e + ⊕_a η ∘ M_{c(a)}⁻¹`, an anti-linear
  `ν` represented by `To_j T_a η` with `⊕̂_a ν` represented by `D x`;
* (R2) `⊕̂_a π̂_a = ⊕̂_a`: `ρ_a` of a representative of an anti-linear `ν` represents an
  anti-linear `ν'` whose hat gluing has the representatives of `⊕̂_a ν`;
* (R3) `ker ⊕̂_a ∩ im π̂_a = 0`: a representative of an anti-linear `ν`, invariant under `ρ_a`,
  with `⊕̂_a ν` represented by `0`, is `0`. -/
def T4zwPt : Prop :=
  (∀ j (p : t4gOQ L hsq (c j)), p.1.1 ≠ 0 →
    ∀ (η : (t4zSE L hsq (c j)) 0) (ηf : Section E twoSpheres) (e : E)
      (x : (secSc As δs h0s hmonos) 0), IsRep ηf η.1 → Continuous ηf →
      IsMatchingSection twoSpheres ηf →
      torusEta x = (fun y => e + nodeSec_G Neck.stdCutoff p.1.1 ηf
        (nodeSa_mobInv (nodeSa_c p.1.1) y)) →
      ∃ ν : Form E twoSpheres, (AO ν) ∧
        IsFormRep (A := c₀.A) ν (t4zhTo L hsq c₀ (qs j) 0 ((TA j) p.1.1 0 η)).1 ∧
        IsFormRep (A := As) (zwHat p.1.1 ν) (crSc (torusJ L J₀ hsq) Gs δs h0s hmonos 0 x).1) ∧
  (∀ j (p : t4gOQ L hsq (c j)), p.1.1 ≠ 0 → ∀ (ν : Form E twoSpheres) (ξ : (SF) 0),
    (AO ν) → IsFormRep (A := c₀.A) ν ξ.1 →
    ∃ ν' : Form E twoSpheres, (AO ν') ∧
      IsFormRep (A := c₀.A) ν' (t4zhRho L hsq c₀ 0 p.1.1 ξ).1 ∧
      ∀ v : (fibreBlocks As δs h0s hmonos) 0, IsFormRep (A := As) (zwHat p.1.1 ν) v →
        IsFormRep (A := As) (zwHat p.1.1 ν') v) ∧
  (∀ j (p : t4gOQ L hsq (c j)), p.1.1 ≠ 0 → ∀ (ν : Form E twoSpheres) (ξ : (SF) 0),
    (AO ν) → IsFormRep (A := c₀.A) ν ξ.1 → t4zhRho L hsq c₀ 0 p.1.1 ξ = ξ →
    IsFormRep (A := As) (zwHat p.1.1 ν) (0 : (fibreBlocks As δs h0s hmonos) 0) → ξ = 0)

end Pt

/-! ## 4. `T4zgFwdC` -/

section Fwd

variable {L : TorusLattice E} {J₀ : E →L[ℝ] E} {hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E}
  {q' : TorusQ L} {As : SectionAtlas (E := E) sphere3 (fun _ => q')} {Gs : GlueData As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs} {N : ℕ} {c₀ : T4gNode L}
  {qs : Fin N → TorusQ L}

local notation "E₀" => secSc As δs h0s hmonos
local notation "F₀" => t4zkFS L hsq As δs h0s hmonos
local notation "SF" => t4zfSF L hsq c₀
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
local notation "AO" ν => IsAntiOff (torus4NodeJ J₀ hsq) twoSpheres
  (fun _ => nodeQ_c (E := E) c₀.q) ν

variable (HT : T4zwTransOut L hsq As δs h0s hmonos c₀)

local notation "Ĝ" => t4zwG L hsq As δs h0s hmonos c₀ HT

lemma t4zw_rep {a : ℂ} (ha : a ∈ t4kΛ) : ZwHatRep L hsq As δs h0s hmonos c₀ a (Ĝ a) :=
  (zw_exists_glob L hsq As δs h0s hmonos c₀ HT).choose_spec.1 a ha

/-- **(4.18) for `t4zwG`.** -/
lemma t4zw_c1 (HP : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs) (j : Fin N) (p : t4gOQ L hsq (c j))
    (hp : p.1.1 ≠ 0) (η : (t4zSE L hsq (c j)) 0) (ηf : Section E twoSpheres) (e : E)
    (x : (E₀) 0) (hr : IsRep ηf η.1) (hc : Continuous ηf) (hm : IsMatchingSection twoSpheres ηf)
    (hx : torusEta x = (fun y => e + nodeSec_G Neck.stdCutoff p.1.1 ηf
      (nodeSa_mobInv (nodeSa_c p.1.1) y))) :
    Ĝ p.1.1 0 (t4zhTo L hsq c₀ (qs j) 0 ((TA j) p.1.1 0 η)) =
      crSc (torusJ L J₀ hsq) Gs δs h0s hmonos 0 x := by
  obtain ⟨ν, hν, h1, h2⟩ := HP.1 j p hp η ηf e x hr hc hm hx
  exact Subtype.ext (IsFormRep.unique (t4zw_rep HT (zr_mem_t4kΛ p hp) ν _ hν h1) h2)

/-- **`Ĝ(a) ρ_a = Ĝ(a)` for `t4zwG`.** -/
lemma t4zw_c2 (HP : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs) (j : Fin N) (p : t4gOQ L hsq (c j))
    (hp : p.1.1 ≠ 0) (ξ : (SF) 0) :
    Ĝ p.1.1 0 (t4zhRho L hsq c₀ 0 p.1.1 ξ) = Ĝ p.1.1 0 ξ := by
  have hΛ := zr_mem_t4kΛ p hp
  have e := Continuous.ext_on (zr_dense_formsSub (torus4NodeJ J₀ hsq))
    ((Ĝ p.1.1 0).continuous.comp (t4zhRho L hsq c₀ 0 p.1.1).continuous) (Ĝ p.1.1 0).continuous
    (fun y hy => by
      obtain ⟨ν, hν, hr⟩ := hy
      obtain ⟨ν', hν', hr', hsub⟩ := HP.2.1 j p hp ν y hν hr
      exact Subtype.ext (IsFormRep.unique (t4zw_rep HT hΛ ν' _ hν' hr')
        (hsub _ (t4zw_rep HT hΛ ν y hν hr))))
  exact congrFun e ξ

/-- **The inverse family of the chart `j` against `t4zwG`**: `Ĝ'_j(a) w` is invariant under `ρ_a`
and represents an anti-linear form whose hat gluing is represented by `w`. -/
lemma t4zw_inv (HP : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs) {j : Fin N}
    {B : Set ℂ} {Rf : ℂ → ScOperator (E₀) (BL j)}
    (hB : ∀ a ∈ B, a ≠ 0 ∧ ‖a‖ < saA1 (c j).hG) (hrep : T4nInvRep As δs h0s hmonos c j B Rf)
    {R : ScOperator (F₀) (E₀)} (hR : ∀ m y, crSc (torusJ L J₀ hsq) Gs δs h0s hmonos m (R m y) = y)
    (p : t4gOQ L hsq (c j)) (hp : p.1.1 ≠ 0) (hpB : p.1.1 ∈ B) (w : (F₀) 0) :
    (∃ ν : Form E twoSpheres, (AO ν) ∧
      IsFormRep (A := c₀.A) ν (t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 w).1 ∧
      IsFormRep (A := As) (zwHat p.1.1 ν) w.1) ∧
    t4zhRho L hsq c₀ 0 p.1.1 (t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 w) =
      t4zgInvOp L hsq c₀ qs j Rf R p.1.1 0 w := by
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
    have hv' : t4zgInvOp L hsq c₀ qs j Rf R a 0 w =
        t4zhRho L hsq c₀ 0 a (t4zhTo L hsq c₀ (qs j) 0 ((TA j) a 0 h)) := by
      rw [hv, ← e1, e3, e2]
    obtain ⟨ν₁, hν₁, h1, h2⟩ := HP.1 j p hp h η 0 x hr hc hm hx
    obtain ⟨ν', hν', hr', hsub⟩ := HP.2.1 j p hp ν₁ _ hν₁ h1
    refine ⟨ν', hν', ?_, ?_⟩
    · rw [hv']
      exact hr'
    · have h2' := hsub _ h2
      rwa [hR] at h2'
  · rw [hv]
    exact saFLvl_idem _ _ _ _ _ _ _ _ _ _ 0 a _

/-- **`t4zwG` is injective on `{ρ_a ξ = ξ}`**, from (R1)–(R3), the density of the
representatives of forms and the inverse family of the chart `j`. -/
lemma t4zw_c3 (hδ : 0 < δs 0) (HP : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs) (j : Fin N)
    (p : t4gOQ L hsq (c j)) (hp : p.1.1 ≠ 0) (ξ : (SF) 0)
    (hξ : t4zhRho L hsq c₀ 0 p.1.1 ξ = ξ) (h0 : Ĝ p.1.1 0 ξ = 0) : ξ = 0 := by
  have hΛ := zr_mem_t4kΛ p hp
  obtain ⟨BR, -, hpB, hB, -, hrep⟩ := t4zg_local L hsq As δs h0s hmonos c₀ qs j p hp
  obtain ⟨R, hR⟩ := t4zg_exists_rinvS (torusJ L J₀ hsq) Gs δs h0s hmonos hδ
  set a := p.1.1 with ha
  set ρ := t4zhRho L hsq c₀ 0 a
  set G' := t4zgInvOp L hsq c₀ qs j BR.2 R a 0
  have hρρ : ∀ y, ρ (ρ y) = ρ y := fun y => saFLvl_idem _ _ _ _ _ _ _ _ _ _ 0 a y
  -- `ρ Ĝ' Ĝ ρ = ρ` on the representatives of forms
  have key : ∀ y : (SF) 0, y.1 ∈ formsSub (torus4NodeJ J₀ hsq) c₀.A nodeWeights
      nodeWeights_spec.1.le nodeWeights_spec.2.1 → ρ (G' (Ĝ a 0 (ρ y))) = ρ y := by
    intro y hy
    obtain ⟨ν, hν, hr⟩ := hy
    obtain ⟨ν', hν', hr', hsub⟩ := HP.2.1 j p hp ν y hν hr
    set w := Ĝ a 0 (ρ y)
    have hw : IsFormRep (A := As) (zwHat a ν') w.1 := t4zw_rep HT hΛ ν' _ hν' hr'
    obtain ⟨⟨ν₁, hν₁, h1, h2⟩, hfix⟩ := t4zw_inv HP hB hrep hR p hp hpB w
    rw [hfix]
    have hd : G' w - ρ y = 0 := by
      have hneg : ν₁ - ν' = ν₁ + (-1 : ℝ) • ν' := by rw [neg_one_smul, sub_eq_add_neg]
      refine HP.2.2 j p hp (ν₁ - ν') _ ?_ ?_ ?_ ?_
      · rw [hneg]
        exact hν₁.add _ (hν'.smul _ (-1))
      · exact h1.sub hr'
      · rw [map_sub, hfix, hρρ]
      · have := h2.sub hw
        rwa [← zwHat_sub, sub_self] at this
    exact sub_eq_zero.1 hd
  have e := Continuous.ext_on (zr_dense_formsSub (torus4NodeJ J₀ hsq))
    (ρ.continuous.comp (G'.continuous.comp ((Ĝ a 0).continuous.comp ρ.continuous)))
    ρ.continuous key
  have e' := congrFun e ξ
  simp only [Function.comp_apply] at e'
  rw [hξ, h0, map_zero, map_zero] at e'
  exact e'.symm

/-- **The forward family of the hat gluing of forms on `12 | 34`**: `T4zwTransOut`, `T4zwPt` and
`0 < δ₀` give `T4zgFwdC` for the glued family `t4zwG`. -/
theorem t4zw_fwdC (hδ : 0 < δs 0) (HP : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs) :
    T4zgFwdC L hsq As Gs δs h0s hmonos c₀ qs (Ĝ) := by
  refine ⟨t4zw_c1 HT HP, t4zw_c2 HT HP, t4zw_c3 HT hδ HP, fun j p hp => ?_⟩
  obtain ⟨B, hBo, haB, hBΛ, hfam⟩ :=
    (zw_exists_glob L hsq As δs h0s hmonos c₀ HT).choose_spec.2 _ (zr_mem_t4kΛ p hp)
  refine ⟨B ∩ {a | ‖a‖ < saA1 (c j).hG}, hBo.inter (isOpen_lt continuous_norm continuous_const),
    ⟨haB, t4zg_pt_lt p⟩, fun a ha => ⟨t4pZ a ha.2, rfl, (hBΛ ha.1).1⟩,
    fun n => (hfam n).mono inter_subset_left⟩

end Fwd

/-! ## 5. Witnesses -/

section Witness

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) (c₀ : T4gNode L)

/-- **`T4zwTransOut` is satisfiable**: it holds for `dim E = 0`, with `H₁ = H₂ = 0`. -/
theorem t4zwTransOut_witness (hE : Module.finrank ℝ E = 0) :
    T4zwTransOut L hsq As δs h0s hmonos c₀ := by
  intro φ _
  refine ⟨t4zkZero _ _, t4zkZero _ _, fun ν w _ _ => ⟨⟨fun _ _ k => (Fin.cast hE k).elim0,
    fun _ k => (Fin.cast hE k).elim0⟩, ⟨fun _ _ k => (Fin.cast hE k).elim0,
    fun _ k => (Fin.cast hE k).elim0⟩⟩⟩

/-- **`T4zwPt` is satisfiable**: it holds on the family without nodal charts (`N = 0`). -/
theorem t4zwPt_witness (qs : Fin 0 → TorusQ L) : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs :=
  ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0⟩

end Witness

/-! ## 6. Theorem 1.12 on `Z_{0,4}(T^{2n})` with the forward hat gluing of forms constructed -/

section Final

variable [MeasurableSpace E] [BorelSpace E]
variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  (hskew : ∀ v w, inner ℝ (J₀ v) w = -inner ℝ v (J₀ w))
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q')) (Gs : GlueData As)
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

local notation "H0" => t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs
local notation "hLK" => t4fHL hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "hKK" => t4fH322s hskew (t4zf_H0 L hsq hskew As δs h0s hmonos c₀ qs)
local notation "HS" => t4zh_same L hsq hskew As δs h0s hmonos c₀ qs (hLK) (hKK)

variable (HT : T4zwTransOut L hsq As δs h0s hmonos c₀) (HP : T4zwPt L hsq As Gs δs h0s hmonos c₀ qs)
  (k' : ℕ) (δ' : ℝ) (hδs : 0 < δs 0)

set_option quotPrecheck false in
local notation "GW" => t4zwG L hsq As δs h0s hmonos c₀ HT

set_option quotPrecheck false in
local notation "GI" => t4zgInv L hsq As δs h0s hmonos c₀ qs (t4zgR (L := L) (hsq := hsq) Gs hδs)

set_option quotPrecheck false in
local notation "HC" => t4zr_fibCharts (hskew := hskew) (hLK) (hKK)
  (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j)) (t4zg_hatC hδs (t4zw_fwdC HT hδs HP))

set_option quotPrecheck false in
local notation "HTr" => t4zt_trans Gs (fun s j => T4gNodeChartE.chart (t4f_chartE hskew (H0) s j))
  (t4zf_coordsK L hsq hskew As Gs δs h0s hmonos c₀ qs (HC) (HS))

local notation "TF" => t4fTF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "LF" => t4fLF L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs)
local notation "FbZ" => t4zbFb L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (HTr)
local notation "PZ" => t4zb_proposition_3_39 L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HTr)
local notation "ιZ" => t4zbFibRep L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HTr) k' δ'
local notation "hdZ" => t4zbFibRep_dbarInDom L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs)
  (hLK) (hKK) (HTr) k' δ'
local notation "cZ" => t4zbCover L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HTr)
local notation "hZ" => t4zb_crProps L hsq hskew As Gs δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK)
  (HTr) k' δ' hδs

/-- **Memoir Theorem 1.12 on `Z_{0,4}(T^{2n})`, `ev = (ev₁, γ)`, `τ = vol_Λ ⊗ b`** (p. 9), as
`memoir_theorem_1_12_torus4_zg` with the forward hat gluing of forms constructed (`t4zwG`,
`t4zw_fwdC`) in place of `T4zgFwdC`: what remains of the hat gluing of forms is the constant
transfer `T4zwTransOut` (satisfiable by `t4zwTransOut_witness`) and the statements `T4zwPt` on
single forms at the parameters of the charts (satisfiable by `t4zwPt_witness`). -/
theorem memoir_theorem_1_12_torus4_zw [Fact L.Cocompact]
    (hcs : GromovCompactness (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ))
    (o : OrientationRep (dbarSection (TF) (LF) (FbZ) (PZ) (ιZ) (hdZ) (cZ) (hZ)))
    (ho : o.a = sectionRepOfFunctor (gwStructure (TF) (LF) (FbZ) (PZ) (cZ)) rfl _
      (dbarFunctor_mem_fredholm (hZ)).1)
    (ev : ScMap (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold (t4fTarget L))
    (hev : ∀ z, (ev.toFun z).down =
      t4γEvGamma L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) z)
    {m₀ : ℕ} (hm₀ : m₀ + 1 = Module.finrank ℝ E)
    (hsheet : T4fSheet L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ)
      (PZ) (ιZ) (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1)) :
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.AdmitsBumpFunctions ∧
    (gwBundle (TF) (LF) (FbZ) (PZ) (cZ)).polyfold.boundary = ∅ ∧
    T4fValue L hsq hskew As δs h0s hmonos (t4zFam L c₀ qs) (hLK) (hKK) (TF) (LF) (FbZ) (PZ) (ιZ)
      (hdZ) (cZ) (hZ) o ev
      (((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1) ∧
    ((torusBasis hm₀).addHaar (torusDomain L Fact.out)).toReal * 1 ≠ 0 :=
  memoir_theorem_1_12_torus4_zg L hsq hskew As Gs δs h0s hmonos c₀ qs (GW) k' δ' hδs
    (t4zw_fwdC HT hδs HP) hcs o ho ev hev hm₀ hsheet

end Final

end GWMemoir
