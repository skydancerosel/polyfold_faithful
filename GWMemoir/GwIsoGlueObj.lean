import GWMemoir.GwIsoGlueReg
import GWMemoir.GwIsoUnif

/-!
# The objects `Ψ(a, v)` over the full core at the self-node, and the isomorphisms `g_a`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 (p. 67),
Definition 3.11 and Proposition 3.12 (pp. 68–69), at the self-node of `sphereNode`, for the
constant map `u ≡ 0` into `Q = E` and its isotropy group `ℤ/2 = {1, R}`.

For `v ∈ SE₀ = H^{3,δ₀}_c` with section `η_v` (`gwIsoU_eta`) and `0 < |a| < 1/2`:

* `gwIsoG_sec_eta`: `η_v` is continuous and locally `H³` off `±e₂` (`gwIsoU_hloc`);
* **`gwIsoG_obj`**: `Ψ(a, v)`, the glued map `⊕_a η_v` on the torus `S_a` as a stable map of
  class `(3, δ₀)` (`gwIsoG_stableMap`);
* **`gwIsoG_obj_act`**: `Ψ(a, g v) = Ψ(a, v) ∘ g_a` with `g_a = gwIsoT_dIso g` (`R_a` for
  `g = R`); the action on the gluing parameter is `g ∗ a = a` in the neck charts `χ`, `χ ∘ R`
  (`gwIsoT_plumbing_R`);
* **`gwIsoG_iso`**: `g_a : Ψ(a, v) → Ψ(a, g v)` as an isomorphism of stable maps;
  `gwIsoG_dIso_mul`, `gwIsoG_dIso_one`: `g ↦ g_a` is an action of `ℤ/2` on `S_a`;
  `gwIsoG_iso_ne`: for `g ≠ 1` the domain map of `g_a` is not the identity;
* **`gwIsoG_Psi`**, **`gwIsoG_PsiIso`**: over every point `(a, v)` of the core of the
  sc-smooth splicing `gwIsoKS_splicing` (`|a| < a₁`), the object `Ψ(a, v)`, which is the
  slice object `gwIsoU_obj v` for `a = 0` and `gwIsoG_obj a v` for `a ≠ 0`, and an isomorphism
  `Ψ(a, v) → Ψ(a, g v)` for every `g ∈ ℤ/2` (`(a, g v)` lies in the core by
  `gwIsoKS_core_actG`);
* **`gwIsoG_witness_obj`**: for every `E ≠ 0` there are an atlas, weights and a point `(a, v)`
  of the core with `a ≠ 0`, `R v ≠ v`, and the isomorphism `R_a : Ψ(a, v) → Ψ(a, R v)` with
  `R_a ≠ 1`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The action of `ℤ/2` on `S_a` -/

section Dom

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

lemma gwIsoG_dIso_of_zero {g : Multiplicative (ZMod 2)} (hg : Multiplicative.toAdd g = 0)
    (y : (gwIsoT_surf ha0 ha).S) : (gwIsoT_dIso ha0 ha g).φ y = y := by
  unfold gwIsoT_dIso
  rw [if_pos hg]
  rfl

lemma gwIsoG_dIso_of_one {g : Multiplicative (ZMod 2)} (hg : Multiplicative.toAdd g = 1)
    (y : (gwIsoT_surf ha0 ha).S) : (gwIsoT_dIso ha0 ha g).φ y = gwIsoT_Rsa a y := by
  unfold gwIsoT_dIso
  rw [if_neg (by rw [hg]; exact gwIso_one_ne_zero)]
  exact gwIsoT_Rn_apply ha0 ha y

lemma gwIsoG_dIso_one (y : (gwIsoT_surf ha0 ha).S) : (gwIsoT_dIso ha0 ha 1).φ y = y :=
  gwIsoG_dIso_of_zero ha0 ha rfl y

/-- `g_a ∘ g_a = 1`. -/
lemma gwIsoG_dIso_invol (g : Multiplicative (ZMod 2)) (y : (gwIsoT_surf ha0 ha).S) :
    (gwIsoT_dIso ha0 ha g).φ ((gwIsoT_dIso ha0 ha g).φ y) = y := by
  rcases gwIsoU_toAdd g with hg | hg
  · rw [gwIsoG_dIso_of_zero ha0 ha hg, gwIsoG_dIso_of_zero ha0 ha hg]
  · rw [gwIsoG_dIso_of_one ha0 ha hg, gwIsoG_dIso_of_one ha0 ha hg]
    exact gwIsoT_Rsa_Rsa y

lemma gwIsoG_dIso_fun_zero {g : Multiplicative (ZMod 2)} (hg : Multiplicative.toAdd g = 0) :
    ((gwIsoT_dIso ha0 ha g).φ : (gwIsoT_surf ha0 ha).S → (gwIsoT_surf ha0 ha).S) = id :=
  funext (gwIsoG_dIso_of_zero ha0 ha hg)

lemma gwIsoG_dIso_fun_one {g : Multiplicative (ZMod 2)} (hg : Multiplicative.toAdd g = 1) :
    ((gwIsoT_dIso ha0 ha g).φ : (gwIsoT_surf ha0 ha).S → (gwIsoT_surf ha0 ha).S) =
      gwIsoT_Rsa a :=
  funext (gwIsoG_dIso_of_one ha0 ha hg)

/-- **`g ↦ g_a` is an action**: `(g h)_a = g_a ∘ h_a`. -/
lemma gwIsoG_dIso_mul (g h : Multiplicative (ZMod 2)) (y : (gwIsoT_surf ha0 ha).S) :
    (gwIsoT_dIso ha0 ha (g * h)).φ y = (gwIsoT_dIso ha0 ha g).φ ((gwIsoT_dIso ha0 ha h).φ y) := by
  have hgh : Multiplicative.toAdd (g * h) = Multiplicative.toAdd g + Multiplicative.toAdd h :=
    toAdd_mul g h
  rcases gwIsoU_toAdd g with hg | hg <;> rcases gwIsoU_toAdd h with hh | hh
  · rw [gwIsoG_dIso_fun_zero ha0 ha (by rw [hgh, hg, hh, add_zero]),
      gwIsoG_dIso_fun_zero ha0 ha hh, gwIsoG_dIso_fun_zero ha0 ha hg]
    rfl
  · rw [gwIsoG_dIso_fun_one ha0 ha (by rw [hgh, hg, hh, zero_add]),
      gwIsoG_dIso_fun_one ha0 ha hh, gwIsoG_dIso_fun_zero ha0 ha hg]
    rfl
  · rw [gwIsoG_dIso_fun_one ha0 ha (by rw [hgh, hg, hh, add_zero]),
      gwIsoG_dIso_fun_zero ha0 ha hh, gwIsoG_dIso_fun_one ha0 ha hg]
    rfl
  · rw [gwIsoG_dIso_fun_zero ha0 ha (by rw [hgh, hg, hh]; decide),
      gwIsoG_dIso_fun_one ha0 ha hh, gwIsoG_dIso_fun_one ha0 ha hg]
    exact (gwIsoT_Rsa_Rsa y).symm

/-- For `g ≠ 1`, the domain map `g_a` is not the identity. -/
lemma gwIsoG_dIso_ne {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) :
    gwIsoT_dIso ha0 ha g ≠ NodalSurface.Iso.refl _ := by
  have hg1 : Multiplicative.toAdd g ≠ 0 := fun h => hg (Multiplicative.toAdd.injective h)
  unfold gwIsoT_dIso
  rw [if_neg hg1]
  exact gwIsoT_Rn_ne_refl ha0 ha

end Dom

/-! ## 2. The objects `Ψ(a, v)` and the isomorphisms `g_a` -/

section Obj

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A)
  {β : ℝ → ℝ} (hβ : IsCutoff β) {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

local notation "SE" => sectionSc A δ h0 hmono hD

include hS in
/-- `η_v` is continuous and locally `H³` off `±e₂`. -/
lemma gwIsoG_sec_eta (x : SE 0) : GwIsoGSec (gwIsoU_eta hD x) := by
  have hc := continuous_of_isContSection (fun _ => rfl) (gwIsoU_eta_spec hD x).1
  exact ⟨hc, fun y hy => gwIsoU_hloc A hS hc (gwIsoU_eta_spec hD x).2.2 hy⟩

/-- **`Ψ(a, v)`**: the glued map `⊕_a η_v` on the torus `S_a`, a stable map of class `(3, δ₀)`
into `(E, ω)`. -/
def gwIsoG_obj (x : SE 0) : StableMap om 1 3 (δ 0) :=
  gwIsoG_stableMap ha0 ha om (δ 0) hβ (gwIsoG_sec_eta hD hS x)

lemma gwIsoG_obj_dom (x : SE 0) : (gwIsoG_obj om hD hS hβ ha0 ha x).dom = gwIsoT_surf ha0 ha :=
  rfl

lemma gwIsoG_obj_u (x : SE 0) :
    (gwIsoG_obj om hD hS hβ ha0 ha x).u = gwIsoG_u β a (gwIsoU_eta hD x) := rfl

include hβ in
/-- **`Ψ(g ∗ (a, v)) = Ψ(a, v) ∘ g_a`** (Definition 3.11): with `g ∗ a = a`,
`⊕_a η_{g v} = (⊕_a η_v) ∘ g_a`. -/
theorem gwIsoG_obj_act (g : Multiplicative (ZMod 2)) (x : SE 0) (y : (gwIsoT_surf ha0 ha).S) :
    gwIsoG_u β a (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 x)) y =
      gwIsoG_u β a (gwIsoU_eta hD x) ((gwIsoT_dIso ha0 ha g).φ y) := by
  rw [gwIsoU_eta_act S hD]
  rcases gwIsoU_toAdd g with hg | hg
  · rw [gwIsoG_dIso_of_zero ha0 ha hg]
    have e : (fun y => gwIsoU_eta hD x (gwIso_dom g y)) = gwIsoU_eta hD x := by
      funext y
      exact congrArg (gwIsoU_eta hD x) (if_pos hg)
    rw [e]
  · rw [gwIsoG_dIso_of_one ha0 ha hg]
    have e : (fun y => gwIsoU_eta hD x (gwIso_dom g y)) =
        fun y => gwIsoU_eta hD x (gwIso_R y) := by
      funext y
      exact congrArg (gwIsoU_eta hD x) (if_neg (by rw [hg]; exact gwIso_one_ne_zero))
    rw [e]
    exact gwIsoG_u_R hβ y

/-- **The isomorphism `g_a : Ψ(a, v) → Ψ(a, g v)`** of stable maps (Proposition 3.12). -/
def gwIsoG_iso (g : Multiplicative (ZMod 2)) (x : SE 0) :
    StableMap.Iso (gwIsoG_obj om hD hS hβ ha0 ha x)
      (gwIsoG_obj om hD hS hβ ha0 ha (gwIso_actG A S δ h0 hmono g 0 x)) :=
  ⟨gwIsoT_dIso ha0 ha g, fun y => by
    change gwIsoG_u β a (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 x))
        ((gwIsoT_dIso ha0 ha g).φ y) = gwIsoG_u β a (gwIsoU_eta hD x) y
    rw [gwIsoG_obj_act S hD hβ ha0 ha]
    exact congrArg (gwIsoG_u β a (gwIsoU_eta hD x)) (gwIsoG_dIso_invol ha0 ha g y)⟩

lemma gwIsoG_iso_φ (g : Multiplicative (ZMod 2)) (x : SE 0) :
    (gwIsoG_iso om S hD hS hβ ha0 ha g x).φ = gwIsoT_dIso ha0 ha g := rfl

/-- For `g ≠ 1` the isomorphism `g_a` moves points of `S_a`. -/
lemma gwIsoG_iso_ne {g : Multiplicative (ZMod 2)} (hg : g ≠ 1) (x : SE 0) :
    (gwIsoG_iso om S hD hS hβ ha0 ha g x).φ ≠ NodalSurface.Iso.refl _ :=
  gwIsoG_dIso_ne ha0 ha hg

end Obj

/-! ## 3. The objects over the full core -/

section Core

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (om : SymplecticForm E E) {A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))}
  (S : gwIso_Sym A) (j : Fin A.nn) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
  (hD : SectionsDense A δ h0 hmono) (hS : gwIso2_IsStd A) (hF : gwIsoKI_Far A)
  (hδ0 : 0 < δ 0) (hδ : δ 0 < 2 * Real.pi) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "SE" => sectionSc A δ h0 hmono hD

lemma gwIsoG_core_lt {p : ℂ × SE 0} (hp : p ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core) :
    ‖p.1‖ < 1 / 2 :=
  gwIsoKP_a1_half hF ((gwIsoKS_core_iff S j hβ hF hD hδ0 p.1 p.2).1 hp).1

/-- **`Ψ` on the core of the splicing**: `Ψ(0, v) = η_v` on `sphereNode` (`gwIsoU_obj`), and
`Ψ(a, v) = ⊕_a η_v` on the torus `S_a` for `a ≠ 0` (`gwIsoG_obj`). -/
def gwIsoG_Psi (p : ℂ × SE 0) (hp : p ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core) :
    StableMap om 1 3 (δ 0) :=
  if h : p.1 = 0 then gwIsoU_obj om hD hS hF hδ0 hδ p.2
  else gwIsoG_obj om hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ hp) p.2

lemma gwIsoG_Psi_zero {p : ℂ × SE 0} (hp : p ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core)
    (h : p.1 = 0) :
    gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ p hp = gwIsoU_obj om hD hS hF hδ0 hδ p.2 := dif_pos h

lemma gwIsoG_Psi_ne {p : ℂ × SE 0} (hp : p ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core)
    (h : p.1 ≠ 0) :
    gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ p hp =
      gwIsoG_obj om hD hS hβ h (gwIsoG_core_lt S j hD hF hδ0 hβ hp) p.2 := dif_neg h

/-- The point `g ∗ (a, v) = (a, g v)` of the core. -/
lemma gwIsoG_core_act (g : Multiplicative (ZMod 2)) {p : ℂ × SE 0}
    (hp : p ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core) :
    (p.1, gwIso_actG A S δ h0 hmono g 0 p.2) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core :=
  gwIsoKS_core_actG S j hβ hF hD hδ0 g hp

/-- **The isomorphism `Ψ(g, (a, v)) : Ψ(a, v) → Ψ(a, g v)` over the full core**: `g` on
`sphereNode` for `a = 0` (`gwIsoU_iso`) and `g_a` on `S_a` for `a ≠ 0` (`gwIsoG_iso`). -/
def gwIsoG_PsiIso (g : Multiplicative (ZMod 2)) (p : ℂ × SE 0)
    (hp : p ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core) :
    StableMap.Iso (gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ p hp)
      (gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ _ (gwIsoG_core_act S j hD hF hδ0 hβ g hp)) := by
  by_cases h : p.1 = 0
  · rw [gwIsoG_Psi_zero om S j hD hS hF hδ0 hδ hβ hp h,
      gwIsoG_Psi_zero om S j hD hS hF hδ0 hδ hβ (gwIsoG_core_act S j hD hF hδ0 hβ g hp) h]
    exact gwIsoU_iso om S hD hS hF hδ0 hδ g p.2
  · rw [gwIsoG_Psi_ne om S j hD hS hF hδ0 hδ hβ hp h,
      gwIsoG_Psi_ne om S j hD hS hF hδ0 hδ hβ (gwIsoG_core_act S j hD hF hδ0 hβ g hp) h]
    exact gwIsoG_iso om S hD hS hβ h _ g p.2

/-- **Over every point of the core, `Ψ(a, v)` is a stable map of class `(3, δ₀)` with an
isomorphism to `Ψ(a, g v)` for every `g ∈ ℤ/2`**; for `a ≠ 0` its domain is the torus `S_a` and
the isomorphism is `g_a`, with `⊕_a η_{g v} = (⊕_a η_v) ∘ g_a`. -/
theorem gwIsoG_core_spec (g : Multiplicative (ZMod 2)) (p : ℂ × SE 0)
    (hp : p ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core) :
    Nonempty (StableMap.Iso (gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ p hp)
      (gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ _ (gwIsoG_core_act S j hD hF hδ0 hβ g hp))) ∧
    ∀ h : p.1 ≠ 0,
      (gwIsoG_Psi om S j hD hS hF hδ0 hδ hβ p hp).dom =
        gwIsoT_surf h (gwIsoG_core_lt S j hD hF hδ0 hβ hp) ∧
      ∀ y : (gwIsoT_surf h (gwIsoG_core_lt S j hD hF hδ0 hβ hp)).S,
        gwIsoG_u β p.1 (gwIsoU_eta hD (gwIso_actG A S δ h0 hmono g 0 p.2)) y =
          gwIsoG_u β p.1 (gwIsoU_eta hD p.2)
            ((gwIsoT_dIso h (gwIsoG_core_lt S j hD hF hδ0 hβ hp) g).φ y) :=
  ⟨⟨gwIsoG_PsiIso om S j hD hS hF hδ0 hδ hβ g p hp⟩, fun h =>
    ⟨by rw [gwIsoG_Psi_ne om S j hD hS hF hδ0 hδ hβ hp h]; rfl,
      gwIsoG_obj_act S hD hβ h _ g p.2⟩⟩

end Core

/-! ## 4. Witness -/

section Witness

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Witness**: for every `E ≠ 0`, every symplectic form `ω` on `E`, every cut-off `β` and
every weight sequence with `0 < δ₀ < 2π`, there are an `R`-symmetric atlas with stereographic
neck charts and `gwIsoKI_Far`, a neck `j`, the density of the smooth sections, a gluing
parameter `a ≠ 0` and a vector `v` with `R v ≠ v` such that `(a, v)` and `(a, R v)` lie in the
core of `gwIsoKS_splicing`, and the isomorphism `R_a : Ψ(a, v) → Ψ(a, R v)` of the glued maps on
`S_a` has a domain map which is not the identity. -/
theorem gwIsoG_witness_obj [Nontrivial E] (om : SymplecticForm E E) {β : ℝ → ℝ}
    (hβ : IsCutoff β) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hδ0 : 0 < δ 0)
    (hδ : δ 0 < 2 * Real.pi) :
    ∃ (A : SectionAtlas (E := E) sphereNode (fun _ => (0 : E))) (S : gwIso_Sym A)
      (j : Fin A.nn) (hF : gwIsoKI_Far A) (hS : gwIso2_IsStd A)
      (hD : SectionsDense A δ h0 hmono) (v : (sectionSc A δ h0 hmono hD) 0) (a : ℂ)
      (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2),
      gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v ≠ v ∧
      (a, v) ∈ (gwIsoKS_splicing S j hβ hF hD hδ0).core ∧
      (a, gwIso_actG A S δ h0 hmono (Multiplicative.ofAdd 1) 0 v) ∈
        (gwIsoKS_splicing S j hβ hF hD hδ0).core ∧
      (gwIsoG_iso om S hD hS hβ ha0 ha (Multiplicative.ofAdd 1) v).φ ≠
        NodalSurface.Iso.refl _ := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨A, S, j, hF, hS, hW⟩ := gwIsoKD_witness (fun _ => (0 : E)) e he
  obtain ⟨hD, v, -, -, hne, hK⟩ := hW δ h0 hmono hδ0 hδ hβ
  have ha1 := gwIsoKP_a1_pos (A := A) hF
  set a : ℂ := ((gwIsoKP_a1 A hF / 2 : ℝ) : ℂ)
  have hna : ‖a‖ = gwIsoKP_a1 A hF / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hlt : ‖a‖ < gwIsoKP_a1 A hF := by rw [hna]; linarith
  have ha0 : a ≠ 0 := fun h => by rw [h, norm_zero] at hna; linarith
  obtain ⟨hK1, hK2⟩ := hK a hlt
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := fun h =>
    gwIso_one_ne_zero (congrArg Multiplicative.toAdd h)
  exact ⟨A, S, j, hF, hS, hD, v, a, ha0, gwIsoKP_a1_half hF hlt, hne, hK1, hK2,
    gwIsoG_iso_ne om S hD hS hβ ha0 _ hg v⟩

end Witness

end GWMemoir
