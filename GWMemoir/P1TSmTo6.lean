import GWMemoir.P1TSmTo5

/-!
# The charts at `D₁₂₃` and the smooth chart: the normalized map, pointwise

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50) and
Lemma 3.17 (p. 72), for the chart map `τ : T → Ψ_sm` of `GWMemoir.P1TSmTo1`.

Over `a ≠ 0` the section part of the chart map at `q = (λ, a, η)` is
`ξ(y) = ex_y⁻¹(M_p⁻¹ M_c G(Θ_T y))` (`p1tst_tau_xi_apply`), `G` the glued map and
`Θ_T = S_a ∘ M_{V(κ)}` (`GWMemoir.P1TSmTo4`).  The glued map is written in `ℝ³` by the blended
point `p1nsKE β a θ A Z` of `GWMemoir.P1NSmTo8`, at the point `θ = Θ_T y` of the glued sphere.
This file takes `θ` as an independent variable of the pointwise function, so that the same
function serves for every normalization, and then inserts `θ = Θ_T(a, κ)(y)`.

* `p1tsThf l`, **`contMDiffAt_p1tsThf`**: `(a, κ, y) ↦ Θ_T(a, κ)(y)` is jointly `C^∞` on
  `0 < |a| < 1/2`, `P1TripLam l κ`;
* `p1tsYg`, `p1tsXg`: the normalized point `M_p⁻¹ M_c N(p1nsKE β a θ A Z)` and the section read
  in the chart at `z`, as functions of `(a, θ, p, x, A, Z)`; **`contMDiffAt_p1tsYg`**,
  **`contMDiffAt_p1tsXg`**: jointly `C^∞` where `0 < |a| < 1/2`, `p1nsKE ≠ 0` and the inner
  product is not `0`;
* **`p1tstNorm_eq_KE`**: `M_p⁻¹ u_x M_{W_T}(y) = M_p⁻¹ M_c N(p1nsKE β a (Θ_T y) A Z)`;
* **`p1tst_tau_xi_eq_KE`**, **`p1tst_KE_hemi`**, **`p1tst_tcc_xi_eq`**: the section part of `τ`
  on the overlap, in closed form, in the hemisphere, and read in the chart at `z`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold GWMemoir.Neck

noncomputable section

namespace GWMemoir

/-! ## 1. `Θ_T` jointly in `(a, κ, y)` -/

section Th

/-- The joint map of `Θ_T`: `(a, κ, y) ↦ S_a(M_{V(κ)}(y))`. -/
def p1tsThf (l : ℂ) (q : ℂ × ℂ × S2) : S2 := p1tsSf (q.1, p1Mob (p1tsV1 l q.2.1) q.2.2)

lemma p1tsTh_eq_f (l : ℂ) {a : ℂ} (ha : a ∈ t4kΛ) (κ : ℂ) (y : S2) :
    p1tsTh l a κ y = p1tsThf l (a, κ, y) :=
  p1tsS_eq_f ha _

/-- **`(a, κ, y) ↦ Θ_T(a, κ)(y)` is jointly `C^∞`** on `0 < |a| < 1/2`, `P1TripLam l κ`. -/
theorem contMDiffAt_p1tsThf (l : ℂ) {a κ : ℂ} (ha : a ∈ t4kΛ) (hκ : P1TripLam l κ) (y : S2) :
    ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞ (p1tsThf l) (a, κ, y) := by
  have hm : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) 𝓘(ℝ, E2) ∞
      (fun q : ℂ × ℂ × S2 => p1Mob (p1tsV1 l q.2.1) q.2.2) (a, κ, y) :=
    ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (a, κ, y)
      (g := fun q : ℂ × S2 => p1Mob (p1tsV1 l q.1) q.2) (contMDiffAt_p1tsMobV1 hκ y)
      contMDiffAt_snd
  have hp : ContMDiffAt (𝓘(ℝ, ℂ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) ∞
      (fun q : ℂ × ℂ × S2 => (q.1, p1Mob (p1tsV1 l q.2.1) q.2.2)) (a, κ, y) :=
    contMDiffAt_fst.prodMk hm
  exact ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod 𝓘(ℝ, E2)) (g := p1tsSf) (a, κ, y)
    (contMDiffAt_p1tsSf ha _) hp

end Th

/-! ## 2. The pointwise function with the point of the glued sphere as a variable -/

section Gen

variable {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- The model of `ℂ × S² × Conf₃ × ℝ² × ℝ³ × ℝ²`. -/
abbrev p1tsGM : ModelWithCorners ℝ (ℂ × E2 × (E2 × E2 × E2) × E2 × E3 × E2)
    (ModelProd ℂ (ModelProd E2 (ModelProd (ModelProd E2 (ModelProd E2 E2))
      (ModelProd E2 (ModelProd E3 E2))))) :=
  𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (p1I3.prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))))

/-- The pointwise data `(a, θ, p, x, A, Z)`. -/
abbrev P1tsGD := ℂ × S2 × p1Conf3 × E2 × E3 × E2

variable (β) in
/-- **The normalized point** `M_p⁻¹ M_c N(p1nsKE β a θ A Z)` at `(a, θ, p, x, A, Z)`. -/
def p1tsYg (c : p1Conf3) (q : P1tsGD) : S2 :=
  p1MobInv q.2.2.1 (p1Mob c (retr (p1nsKE β q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2)))

variable (β) in
/-- **The section read in the chart at `z`**: `lbM z x (⟪ι y, Y⟫⁻¹ Y - ι y)`, `Y = p1tsYg`,
`y = ψ_z⁻¹(x)`. -/
def p1tsXg (c : p1Conf3) (z : S2) (q : P1tsGD) : E2 :=
  lbM z q.2.2.2.1 ((inner ℝ (s2Inc z q.2.2.2.1) ((p1tsYg β c q : S2) : E3))⁻¹ •
    ((p1tsYg β c q : S2) : E3) - s2Inc z q.2.2.2.1)

include hβ in
/-- **The normalized point is jointly `C^∞`** at `0 < |a| < 1/2` where `p1nsKE ≠ 0`. -/
theorem contMDiffAt_p1tsYg (c : p1Conf3) {q : P1tsGD} (ha : q.1 ∈ t4kΛ)
    (hK : p1nsKE β q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ≠ 0) :
    ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (p1tsYg β c) q := by
  have hθ : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (fun q : P1tsGD => q.2.1) q :=
    contMDiffAt_fst.comp q contMDiffAt_snd
  have hA : ContMDiffAt p1tsGM 𝓘(ℝ, E3) ∞ (fun q : P1tsGD => q.2.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q contMDiffAt_snd)))
  have hZ : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (fun q : P1tsGD => q.2.2.2.2.2) q :=
    contMDiffAt_snd.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q
      (contMDiffAt_snd.comp q contMDiffAt_snd)))
  have hin : ContMDiffAt p1tsGM (𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2)))) ∞
      (fun q : P1tsGD => (q.1, q.2.1, q.2.2.2.2.1, q.2.2.2.2.2)) q :=
    contMDiffAt_fst.prodMk (hθ.prodMk (hA.prodMk hZ))
  have hKE := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ).prod (𝓘(ℝ, E2).prod (𝓘(ℝ, E3).prod 𝓘(ℝ, E2))))
    (g := fun q : ℂ × S2 × E3 × E2 => p1nsKE β q.1 q.2.1 q.2.2.1 q.2.2.2) q
    (contMDiffAt_p1nsKE hβ ha.1 _ _ _) hin
  have hr := ContMDiffAt.comp q (ncM_contMDiffAt_retr hK) hKE
  have hm := ContMDiffAt.comp q ((contMDiff_p1Mob_left c).contMDiffAt) hr
  have hp : ContMDiffAt p1tsGM (p1I3.prod 𝓘(ℝ, E2)) ∞
      (fun q : P1tsGD => (q.2.2.1, p1Mob c (retr (p1nsKE β q.1 q.2.1 q.2.2.2.2.1
        q.2.2.2.2.2)))) q :=
    (contMDiffAt_fst.comp q (contMDiffAt_snd.comp q contMDiffAt_snd)).prodMk hm
  have hfin : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ ((fun q : p1Conf3 × S2 => p1MobInv q.1 q.2) ∘
      (fun q : P1tsGD => (q.2.2.1, p1Mob c (retr (p1nsKE β q.1 q.2.1 q.2.2.2.2.1
        q.2.2.2.2.2))))) q :=
    ContMDiffAt.comp (I' := p1I3.prod 𝓘(ℝ, E2)) q contMDiff_p1MobInv.contMDiffAt hp
  exact hfin

include hβ in
/-- **The section read in a chart is jointly `C^∞`** where `0 < |a| < 1/2`, `p1nsKE ≠ 0` and
`Y` is not orthogonal to `ψ_z⁻¹(x)`. -/
theorem contMDiffAt_p1tsXg (c : p1Conf3) (z : S2) {q : P1tsGD} (ha : q.1 ∈ t4kΛ)
    (hK : p1nsKE β q.1 q.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ≠ 0)
    (hY : inner ℝ (s2Inc z q.2.2.2.1) ((p1tsYg β c q : S2) : E3) ≠ 0) :
    ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (p1tsXg β c z) q := by
  have hx : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ (fun q : P1tsGD => q.2.2.2.1) q :=
    contMDiffAt_fst.comp q (contMDiffAt_snd.comp q (contMDiffAt_snd.comp q contMDiffAt_snd))
  have hYc : ContMDiffAt p1tsGM 𝓘(ℝ, E3) ∞ (fun q : P1tsGD => ((p1tsYg β c q : S2) : E3)) q :=
    (contMDiff_coe_sphere (n := 2)).contMDiffAt.comp q (contMDiffAt_p1tsYg hβ c ha hK)
  have hw : ContMDiffAt p1tsGM 𝓘(ℝ, E2 × E3) ∞
      (fun q : P1tsGD => (q.2.2.2.1, ((p1tsYg β c q : S2) : E3))) q :=
    hx.prodMk_space hYc
  have hfin : ContMDiffAt p1tsGM 𝓘(ℝ, E2) ∞ ((fun w : E2 × E3 =>
      lbM z w.1 ((inner ℝ (s2Inc z w.1) w.2)⁻¹ • w.2 - s2Inc z w.1)) ∘
      (fun q : P1tsGD => (q.2.2.2.1, ((p1tsYg β c q : S2) : E3)))) q :=
    ContMDiffAt.comp q (contDiffAt_p1ns_read z hY).contMDiffAt hw
  exact hfin

end Gen

/-! ## 3. The normalized map and the section part of the chart map -/

section Tau

variable {C : NTChart sphTree2 ntCentre2} {hle : P1NBLe C} {β : ℝ → ℝ} {hβ : IsCutoff β}
  {l : ℂ} {Λ₀ : Set ℂ} {hΛ : Λ₀ ⊆ {κ | P1TripLam l κ}} {κ₀ : ℂ} {c : p1Conf3} {r ρ : ℝ}
  {hR : P1NFRad (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) c r}
  {hS : P1NSGSig (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) p1nsgD r}
  {hE : P1TripObjE0 C} {h1 : ∀ j, (ntA2 C).s0 j = 1} {hΛo : IsOpen Λ₀} {hκ : κ₀ ∈ Λ₀}
  {hρ : 0 < ρ}
  {As : SectionAtlas (E := E2) sphere3 ncMU} {hAs : DiscsInCharts As}
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}
  {ι : Type} {Ob : ι → Set (StableMap omS2 3 3 (C.δ 0))}
  {haut : ∀ α ∈ ⋃ i, Ob i, ∀ g : StableMap.Iso α α, g = StableMap.Iso.refl α}
  {hT : p1t1Ob C hle hβ hΛ κ₀ ρ hR ⊆ ⋃ i, Ob i}
  {r' : ℝ} (hr' : 0 < r') (hrR' : r' ≤ p1SmRad hAs δs h0s hmonos)
  (h₂ : p1SmOb hAs δs h0s hmonos hrR' (C.δ 0) ⊆ ⋃ i, Ob i)

local notation "ΦT" => p1tstT C hle hβ hΛ hR hS hE h1 hΛo hκ hρ hT (haut := haut)
local notation "Φs" => p1ssLift (δ := δs) hr' hrR' h₂ (haut := haut)

/-- The section `η` of the ghost-bubble set of a point of `T`. -/
abbrev p1tstEta (q : (ΦT).O) : Section E2 twoSpheres :=
  p1NEta (p1nb_isStdNeck C) C.δ C.h0 C.hmono (p1nb_dense C) (p1tstX q).1.2

lemma p1tst_mem_t4kΛ (q : (ΦT).O) (ha0 : (p1tstX q).1.1 ≠ 0) : (p1tstX q).1.1 ∈ t4kΛ :=
  ⟨ha0, p1to_half _⟩

/-- **The normalized map in closed form**: at `q = (λ, a, η)`, `a ≠ 0`,
`M_p⁻¹ u_q M_{W_T}(y) = M_p⁻¹ M_c N(p1nsKE β a (Θ_T y) A(Θ_T y) Z(Θ_T y))` for every `A` equal to
`ι η` at height `≤ 4/5` and `Z = nodeSec_G β a ζ`, `ζ` as in `p1ns_gl_neck`. -/
theorem p1tstNorm_eq_KE (q : (ΦT).O) (ha0 : (p1tstX q).1.1 ≠ 0) (p : p1Conf3)
    {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1tstEta q (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1tstEta q (Sum.inr z))
    {Af : S2 → E3} (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 → Af y = incD y (p1tstEta q (Sum.inl y)))
    (y : S2) :
    p1tstNorm c β (p1tstK_lam q) (p1tstX q) ha0 p y =
      p1MobInv p (p1Mob c (retr (p1nsKE β (p1tstX q).1.1
        (p1tsTh l (p1tstX q).1.1 (p1tstK q) y) (Af (p1tsTh l (p1tstX q).1.1 (p1tstK q) y))
        (nodeSec_G β (p1tstX q).1.1 ζ (p1tsTh l (p1tstX q).1.1 (p1tstK q) y))))) := by
  have hΛ := p1tst_mem_t4kΛ q ha0
  have e : nodeSa_mobInv (nodeSa_c (p1tstX q).1.1)
      (p1Mob (p1tstWx (p1tstK_lam q) (p1tstX q) ha0) y) =
        p1tsTh l (p1tstX q).1.1 (p1tstK q) y :=
    p1tst_theta_th ha0 (p1to_half _) (p1tstK_lam q) y
  change p1MobInv p (p1Mob c (p1NGl β (p1tstX q).1.1 (p1NPre p1NLoc (p1tstEta q))
    (nodeSa_mobInv (nodeSa_c (p1tstX q).1.1)
      (p1Mob (p1tstWx (p1tstK_lam q) (p1tstX q) ha0) y)))) = _
  rw [e, p1ns_gl_eq_retr hβ hΛ _ hζ1 hζ2 _ (hAf _)]

/-- **The section part of the chart map in closed form**: on the overlap, with
`p = τ(q).1`, `ξ(y) = ex_y⁻¹(M_p⁻¹ M_c N(p1nsKE β a (Θ_T y) A(Θ_T y) Z(Θ_T y)))`. -/
theorem p1tst_tau_xi_eq_KE {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1tstEta q (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1tstEta q (Sum.inr z))
    {Af : S2 → E3} (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 → Af y = incD y (p1tstEta q (Sum.inl y))) :
    (p1tstX q).1.1 ≠ 0 ∧ ∀ y : S2,
      p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1 y =
        ncM_exInv y (p1MobInv (p1nstTau ΦT Φs q).1 (p1Mob c (retr (p1nsKE β (p1tstX q).1.1
          (p1tsTh l (p1tstX q).1.1 (p1tstK q) y) (Af (p1tsTh l (p1tstX q).1.1 (p1tstK q) y))
          (nodeSec_G β (p1tstX q).1.1 ζ (p1tsTh l (p1tstX q).1.1 (p1tstK q) y)))))) := by
  obtain ⟨ha0, hxi⟩ := p1tst_tau_xi_apply hr' hrR' h₂ hq
  refine ⟨ha0, fun y => ?_⟩
  rw [hxi y, p1tstNorm_eq_KE q ha0 _ hζ1 hζ2 hAf y]

/-- **On the overlap the blended point lies in the hemisphere.** -/
theorem p1tst_KE_hemi {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1tstEta q (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1tstEta q (Sum.inr z))
    {Af : S2 → E3} (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 → Af y = incD y (p1tstEta q (Sum.inl y)))
    (y : S2) :
    p1MobInv (p1nstTau ΦT Φs q).1 (p1Mob c (retr (p1nsKE β (p1tstX q).1.1
      (p1tsTh l (p1tstX q).1.1 (p1tstK q) y) (Af (p1tsTh l (p1tstX q).1.1 (p1tstK q) y))
      (nodeSec_G β (p1tstX q).1.1 ζ (p1tsTh l (p1tstX q).1.1 (p1tstK q) y))))) ∈
        ncM_hemi y := by
  obtain ⟨ha0, hh⟩ := p1tst_norm_hemi hr' hrR' h₂ hq
  rw [← p1tstNorm_eq_KE q ha0 _ hζ1 hζ2 hAf y]
  exact hh y

/-- **The section of the chart map read in the chart at `z`**: on the overlap, at
`y = ψ_z⁻¹(x)`, `Γ_{y → z} ξ(y) = p1tsXg β c z (a, Θ_T y, p, x, A(Θ_T y), Z(Θ_T y))`,
`p = τ(q).1`. -/
theorem p1tst_tcc_xi_eq {q : (ΦT).O} (hq : q ∈ p1nstV ΦT Φs) {ζ : twoSpheres.S → E2}
    (hζ1 : ∀ y : S2, 1 / 2 ≤ p1nsHt y → ζ (Sum.inl y) = tangentCoordChange 𝓘(ℝ, E2) y
      (pt 2 : S2) y (p1tstEta q (Sum.inl y)))
    (hζ2 : ∀ z : S2, ζ (Sum.inr z) = p1tstEta q (Sum.inr z))
    {Af : S2 → E3} (hAf : ∀ y : S2, p1nsHt y ≤ 4 / 5 → Af y = incD y (p1tstEta q (Sum.inl y)))
    (z : S2) (x : E2) :
    tangentCoordChange 𝓘(ℝ, E2) ((extChartAt 𝓘(ℝ, E2) z).symm x) z
        ((extChartAt 𝓘(ℝ, E2) z).symm x)
        (p1H0Sec hAs δs h0s hmonos (p1ssXi hAs δs h0s hmonos (p1nstTau ΦT Φs q)).1
          ((extChartAt 𝓘(ℝ, E2) z).symm x)) =
      p1tsXg β c z ((p1tstX q).1.1,
        p1tsTh l (p1tstX q).1.1 (p1tstK q) ((extChartAt 𝓘(ℝ, E2) z).symm x),
        (p1nstTau ΦT Φs q).1, x,
        Af (p1tsTh l (p1tstX q).1.1 (p1tstK q) ((extChartAt 𝓘(ℝ, E2) z).symm x)),
        nodeSec_G β (p1tstX q).1.1 ζ
          (p1tsTh l (p1tstX q).1.1 (p1tstK q) ((extChartAt 𝓘(ℝ, E2) z).symm x))) := by
  obtain ⟨-, hxi⟩ := p1tst_tau_xi_eq_KE hr' hrR' h₂ hq hζ1 hζ2 hAf
  have hhemi := p1tst_KE_hemi hr' hrR' h₂ hq hζ1 hζ2 hAf ((extChartAt 𝓘(ℝ, E2) z).symm x)
  rw [hxi, p1ns_tcc_exInv z x hhemi]
  rfl

end Tau

end GWMemoir
