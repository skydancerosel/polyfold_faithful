import GWMemoir.NodeUnif
import GWMemoir.Splicing249

/-!
# The fibres of the splicing core at the node, on the Sobolev levels

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.49 (p. 50), the
splicing core `K` (p. 68) and Lemma 3.17 (p. 72), restricted to the nodal pair of the constant
map `u ≡ q` from two spheres joined at a node, one coordinate of `ℝ²ⁿ` at a time.

`GWMemoir.NodeUnif` builds the family `(a, η) ↦ ⊕_a exp_u(η)` on continuous maps.  Here the same
identification is made on the levels of the sc-structure: for `0 < |a| < 1/2`, with
`R = φ(|a|)` and `ϑ` the twist of `a`, the fibre of `K^S` over `a` on level `m`,
`K_a^m = {h ∈ E_m | π_a h = h} = ker ⊖_a`, is mapped by `⊕_a` isomorphically onto
`H^{3+m,δ_m}(Z_a)` (`scFin R`, level `m`), the space of maps on the glued neck in the chart
`ψ` centred at `q`.

* `nodeU_fib m`: `K_a^m` as a closed subspace of `E_m = ℝ ⊕ H^{3+m,δ_m}(ℝ⁺ × S¹) ⊕
  H^{3+m,δ_m}(ℝ⁻ × S¹)` (`scPair`); `nodeU_mem_fib_iff`: it is the set of `h` with `π_a h = h`
  (`piLvl`).
* **`nodeU_fibEquiv m`**: `⊕_a : K_a^m ≃L H^{3+m,δ_m}(Z_a)`, inverse `v ↦ Φ_a⁻¹(v, 0)`;
  `nodeU_fibEquiv_incl`: compatible with the inclusions `E_{m+1} → E_m`.
* **`memoir_core_fibre_node`**: `(a, h) ∈ K^S` iff `h ∈ K_a^0`, and on every level the fibre is
  `⊕_a`-isomorphic to `H^{3+m,δ_m}(Z_a)` compatibly with the inclusions; over `a = 0` the fibre is
  all of `E` (`π₀ = id`).  Witness: the weights `δ_m = (m + 1) c` and the standard cut-off
  (`memoir_core_fibre_node_witness`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Filter Topology Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open Neck

section Fibre

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {R : ℝ} (hR2 : 2 ≤ R) (ϑ : ℝ) (m : ℕ)

/-- The anti-glued part `(Φ_a h).2` of the total glued map on level `m`. -/
def nodeU_antiPart : (scPair δ h0 hmono) m →L[ℝ] ℝ × (scCyl δ h0 hmono) m :=
  (ContinuousLinearMap.snd ℝ ((scFin δ h0 hmono R) m) (ℝ × (scCyl δ h0 hmono) m)).comp
    (Phi δ h0 hmono hβ hR2 ϑ m)

/-- **The fibre `K_a^m = ker ⊖_a` of the splicing core over `a`, on level `m`.** -/
def nodeU_fib : Submodule ℝ ((scPair δ h0 hmono) m) :=
  LinearMap.ker (nodeU_antiPart δ h0 hmono hβ hR2 ϑ m).toLinearMap

lemma nodeU_mem_fib_iff (x : (scPair δ h0 hmono) m) :
    x ∈ nodeU_fib δ h0 hmono hβ hR2 ϑ m ↔ piLvl δ h0 hmono hβ hR2 ϑ m x = x := by
  rw [piLvl_eq_self_iff]
  rfl

/-- `⊕_a` on the fibre. -/
def nodeU_glueFib : nodeU_fib δ h0 hmono hβ hR2 ϑ m →L[ℝ] (scFin δ h0 hmono R) m :=
  ((qrV δ h0 hmono m).comp (Phi δ h0 hmono hβ hR2 ϑ m)).comp
    (nodeU_fib δ h0 hmono hβ hR2 ϑ m).subtypeL

/-- `v ↦ Φ_a⁻¹(v, 0)`, into the fibre. -/
def nodeU_unglueFib : (scFin δ h0 hmono R) m →L[ℝ] nodeU_fib δ h0 hmono hβ hR2 ϑ m :=
  ((Psi δ h0 hmono hβ hR2 ϑ m).comp (gIn δ h0 hmono m)).codRestrict _ fun v => by
    change (Phi δ h0 hmono hβ hR2 ϑ m (Psi δ h0 hmono hβ hR2 ϑ m (gIn δ h0 hmono m v))).2 = 0
    rw [phi_psi]
    rfl

lemma nodeU_phi_of_mem {x : (scPair δ h0 hmono) m} (hx : x ∈ nodeU_fib δ h0 hmono hβ hR2 ϑ m) :
    Phi δ h0 hmono hβ hR2 ϑ m x = gIn δ h0 hmono m ((Phi δ h0 hmono hβ hR2 ϑ m x).1) :=
  Prod.ext rfl hx

/-- **`⊕_a : K_a^m ≃L H^{3+m,δ_m}(Z_a)`** (Lemma 2.48 and Theorem 2.49 (1) on the fibre). -/
def nodeU_fibEquiv : nodeU_fib δ h0 hmono hβ hR2 ϑ m ≃L[ℝ] (scFin δ h0 hmono R) m :=
  ContinuousLinearEquiv.equivOfInverse (nodeU_glueFib δ h0 hmono hβ hR2 ϑ m)
    (nodeU_unglueFib δ h0 hmono hβ hR2 ϑ m)
    (fun x => by
      apply Subtype.ext
      change Psi δ h0 hmono hβ hR2 ϑ m (gIn δ h0 hmono m
        ((Phi δ h0 hmono hβ hR2 ϑ m x.1).1)) = x.1
      rw [← nodeU_phi_of_mem δ h0 hmono hβ hR2 ϑ m x.2, psi_phi])
    (fun v => by
      change (Phi δ h0 hmono hβ hR2 ϑ m (Psi δ h0 hmono hβ hR2 ϑ m (gIn δ h0 hmono m v))).1 = v
      rw [phi_psi]
      rfl)

lemma nodeU_fibEquiv_apply (x : nodeU_fib δ h0 hmono hβ hR2 ϑ m) :
    nodeU_fibEquiv δ h0 hmono hβ hR2 ϑ m x = (Phi δ h0 hmono hβ hR2 ϑ m x.1).1 := rfl

/-- The inclusion `E_{m+1} → E_m` maps `K_a^{m+1}` into `K_a^m`. -/
lemma nodeU_incl_mem {x : (scPair δ h0 hmono) (m + 1)}
    (hx : x ∈ nodeU_fib δ h0 hmono hβ hR2 ϑ (m + 1)) :
    (scPair δ h0 hmono).incl m x ∈ nodeU_fib δ h0 hmono hβ hR2 ϑ m := by
  change (Phi δ h0 hmono hβ hR2 ϑ m ((scPair δ h0 hmono).incl m x)).2 = 0
  rw [← phi_incl]
  have hx' : (Phi δ h0 hmono hβ hR2 ϑ (m + 1) x).2 = 0 := hx
  change ((scCylC δ h0 hmono).incl m (Phi δ h0 hmono hβ hR2 ϑ (m + 1) x).2) = 0
  rw [hx', map_zero]

/-- **`⊕_a` on the fibres commutes with the inclusions.** -/
theorem nodeU_fibEquiv_incl (x : nodeU_fib δ h0 hmono hβ hR2 ϑ (m + 1)) :
    (scFin δ h0 hmono R).incl m (nodeU_fibEquiv δ h0 hmono hβ hR2 ϑ (m + 1) x) =
      nodeU_fibEquiv δ h0 hmono hβ hR2 ϑ m
        ⟨(scPair δ h0 hmono).incl m x.1, nodeU_incl_mem δ h0 hmono hβ hR2 ϑ m x.2⟩ := by
  rw [nodeU_fibEquiv_apply, nodeU_fibEquiv_apply]
  change ((scG δ h0 hmono R).incl m (Phi δ h0 hmono hβ hR2 ϑ (m + 1) x.1)).1 = _
  rw [phi_incl]

end Fibre

section Core

variable (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The fibres of the splicing core at the node** (Memoir pp. 50, 68; Lemma 3.17 on the
Sobolev levels).  For `0 < |a| < 1/2`: `(a, h) ∈ K^S` iff `h ∈ K_a^0`; on every level `m`,
`⊕_a : K_a^m ≃L H^{3+m,δ_m}(Z_a)`, compatibly with the inclusions.  For `a = 0` the fibre is all
of `E`. -/
theorem memoir_core_fibre_node (hδ : 0 < δ 0) :
    (∀ (a : ℂ) (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (h : (scPair δ h0 hmono) 0),
      ((a, h) ∈ spl249_core δ h0 hmono hβ ↔
        h ∈ nodeU_fib δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) 0) ∧
      ∀ m, ∀ x : nodeU_fib δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) (m + 1),
        (scFin δ h0 hmono (glLength a)).incl m
          (nodeU_fibEquiv δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) (m + 1) x) =
        nodeU_fibEquiv δ h0 hmono hβ (two_le_glLength ha0 ha) (glTwist a) m
          ⟨(scPair δ h0 hmono).incl m x.1, nodeU_incl_mem δ h0 hmono hβ _ _ m x.2⟩) ∧
    (∀ h : (scPair δ h0 hmono) 0, ((0 : ℂ), h) ∈ spl249_core δ h0 hmono hβ) ∧
    IsScRetract ((ScBanach.const ℂ).prod (scPair δ h0 hmono)) univ (spl249_core δ h0 hmono hβ) :=
  ⟨fun _ ha0 ha h => ⟨(memoir_splicing_core_2_49_iff δ h0 hmono hβ ha0 ha h).trans Iff.rfl,
      fun m x => nodeU_fibEquiv_incl δ h0 hmono hβ _ _ m x⟩,
    spl249_zero_mem_core δ h0 hmono hβ, memoir_splicing_core_2_49 δ h0 hmono hβ hδ⟩

/-- **Witness**: for the weights `δ_m = (m + 1) c`, `c > 0`, and the standard cut-off, the
hypotheses of `memoir_core_fibre_node` hold; for `a = 1/4` the fibre over `a` is nonempty on
every level (it contains `0`) and `⊕_a` is an isomorphism onto `H^{3+m,δ_m}(Z_a)`. -/
theorem memoir_core_fibre_node_witness {c : ℝ} (hc : 0 < c) :
    ∃ (h0 : 0 ≤ spl249_δ c 0) (hmono : StrictMono (spl249_δ c)),
      ∀ m, Nonempty (nodeU_fib (spl249_δ c) h0 hmono isCutoff_stdCutoff
          (two_le_glLength (a := (1 / 4 : ℂ)) (by norm_num) (by norm_num)) (glTwist (1 / 4)) m ≃L[ℝ]
        (scFin (spl249_δ c) h0 hmono (glLength (1 / 4))) m) :=
  ⟨(spl249_δ_pos hc).le, spl249_δ_mono hc, fun m => ⟨nodeU_fibEquiv _ _ _ _ _ _ m⟩⟩

end Core

end GWMemoir
