import GWMemoir.GwIsoTorusSurf
import GWMemoir.GwIsoAct

/-!
# The involution `R` of the glued torus `S_a` at the self-node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.1 (the action of the
automorphism group on the gluing parameters, p. 17: `σ_{x,y}(g)` and `g ∗ a`), Definition 3.11
and Proposition 3.12 (pp. 68–70: the isomorphisms `g_a : α_{(a,v,η)} → α_{g ∗ (a,v,η)}`), for the
automorphism `R(z) = 1/z` of `sphereNode` (`gwIso_R`), which swaps the two points `±e₂` of the
nodal pair and keeps the marked point `e₀`.

**Which charts, which `a`.**  In the neck charts `χ` at `e₂` and `σ = χ ∘ R` at `-e₂` (those of
`GWMemoir.GwIsoTorusSurf`), `R` reads as the identity between the two disc coordinates
(`gwIso_chi_R`, `gwIsoT_sig_R`).  The plumbing relation `χ(p) σ(q) = c` is then symmetric under
`(p, q) ↦ (R q, R p)` for every `c` (**`gwIsoT_plumbing_R`**), and the relative twist
`σ_{x,y}(R)` of p. 17 is `1`, so `R ∗ a = a`.  Accordingly `R` descends to an automorphism `R_a`
of `S_a` for **every** `0 < |a| < 1/2`, mapping `S_a` to itself; this matches the memoir's
`Ψ(g, (a, v)) = g(a, v)` with `g ∗ a = a` and the invariance of the core
`(a, v) ↦ (a, R v)` (`gwIsoKS_core_actG`).

* `gwIsoT_Rsa`: `R_a` on the pieces: `p ↦ R(p)` on the core (which is `R`-invariant, since
  `D_y = R(D_x)`), and `[s, t] ↦ [R - s, ϑ - t]` on `Z_a`, which exchanges the two ends of the
  neck.
* **`gwIsoT_Phi_Rsa`**: `Φ_a ∘ R_a = -Φ_a`: in the torus `T_a = ℂ/Λ`, `R_a` is `ζ ↦ -ζ`.
* **`gwIsoT_Rn`**: `R_a` as an automorphism of the noded Riemann surface `gwIsoT_surf` (a
  holomorphic diffeomorphism keeping the marked point `e₀`); `gwIsoT_Rn_ne_refl`: it is not the
  identity; `gwIsoT_Rsa_Rsa`: it is an involution.
* `gwIsoT_dIso`: the action of `ℤ/2` on `S_a`, extending `gwIso_dom` on the core
  (`gwIsoT_dIso_core`).
* `gwIsoT_R_witness`: at `a = 1/4`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace GWMemoir

open Neck

/-! ## 1. The neck charts intertwine `R` -/

/-- `σ ∘ R = χ` away from `-e₂`. -/
lemma gwIsoT_sig_R {p : S2} (hp : p ≠ -pt 2) : sig (gwIso_R p) = nodeU_chart p := by
  have h : gwIso_R p ≠ pt 2 := by
    intro h
    rw [← gwIso_R_R p, h, gwIso_R_pt2] at hp
    exact hp rfl
  rw [← gwIso_chi_R h, gwIso_R_R]

/-- **The plumbing relation is `R`-symmetric for every gluing constant**: in the neck charts `χ`
at `e₂` and `σ = χ ∘ R` at `-e₂`, `χ(p) σ(q) = c` iff `χ(R q) σ(R p) = c`. -/
theorem gwIsoT_plumbing_R (c : ℂ) {p q : S2} (hp : p ≠ -pt 2) (hq : q ≠ pt 2) :
    nodeU_chart p * sig q = c ↔ nodeU_chart (gwIso_R q) * sig (gwIso_R p) = c := by
  rw [gwIso_chi_R hq, gwIsoT_sig_R hp, mul_comm]

/-! ## 2. `R_a` on the pieces of `S_a` -/

/-- `R` on the core, which is `R`-invariant. -/
def gwIsoT_Rcore (p : gwIsoT_Core) : gwIsoT_Core :=
  ⟨gwIso_R p.1, p.2.2, by rw [gwIso_R_R]; exact p.2.1⟩

/-- `R` on the neck: `[s, t] ↦ [R - s, ϑ - t]`. -/
def gwIsoT_Rcyl (a : ℂ) (z : Zcyl (glLength a)) : Zcyl (glLength a) :=
  (⟨glLength a - z.1.1, by linarith [z.1.2.2], by linarith [z.1.2.1]⟩, (glTwist a : S1) - z.2)

/-- **`R_a : S_a → S_a`** on the pieces. -/
def gwIsoT_Rsa (a : ℂ) : gwIsoT_Sa a → gwIsoT_Sa a := Sum.map gwIsoT_Rcore (gwIsoT_Rcyl a)

lemma gwIsoT_Rsa_core {a : ℂ} (p : gwIsoT_Core) :
    gwIsoT_Rsa a (Sum.inl p) = Sum.inl (gwIsoT_Rcore p) := rfl

lemma gwIsoT_Rsa_cyl {a : ℂ} (z : Zcyl (glLength a)) :
    gwIsoT_Rsa a (Sum.inr z) = Sum.inr (gwIsoT_Rcyl a z) := rfl

lemma gwIsoT_Rsa_Rsa {a : ℂ} (x : gwIsoT_Sa a) : gwIsoT_Rsa a (gwIsoT_Rsa a x) = x := by
  rcases x with p | z
  · exact congrArg Sum.inl (Subtype.ext (gwIso_R_R p.1))
  · refine congrArg Sum.inr (Prod.ext (Subtype.ext ?_) ?_)
    · change glLength a - (glLength a - z.1.1) = z.1.1; ring
    · change (glTwist a : S1) - ((glTwist a : S1) - z.2) = z.2; abel

lemma gwIsoT_Rsa_mark {a : ℂ} : gwIsoT_Rsa a (gwIsoT_mark a) = gwIsoT_mark a :=
  congrArg Sum.inl (Subtype.ext gwIso_R_pt0)

/-- The neck point `[0, t]` is moved: `R_a` exchanges the two ends of `Z_a`. -/
lemma gwIsoT_Rsa_ne {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2) (t : S1) :
    gwIsoT_Rsa a (Sum.inr (⟨0, le_refl _, by linarith [four_lt_glLength ha0 ha]⟩, t)) ≠
      Sum.inr (⟨0, le_refl _, by linarith [four_lt_glLength ha0 ha]⟩, t) := by
  intro h
  have h1 := congrArg (fun z => z.1.1) (Sum.inr_injective h)
  change glLength a - 0 = 0 at h1
  linarith [four_lt_glLength ha0 ha]

/-! ## 3. `Φ_a ∘ R_a = -Φ_a` -/

section Phi

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

lemma gwIsoT_coord_Rcore (p : gwIsoT_Core) :
    gwIsoT_coord a (Sum.inl (gwIsoT_Rcore p)) = -gwIsoT_coord a (Sum.inl p) := by
  obtain ⟨hn, h2, -, -⟩ := (gwIsoT_core_iff p.1).1 p.2
  change ((gwIsoT_q (nodeU_chart (gwIso_R p.1))).1 + 1, (gwIsoT_q (nodeU_chart (gwIso_R p.1))).2)
    = -((gwIsoT_q (nodeU_chart p.1)).1 + 1, (gwIsoT_q (nodeU_chart p.1)).2)
  rw [gwIso_chi_R h2, nodeSa_sig_eq_inv hn h2, gwIsoT_q_inv (gwIsoT_chi_ne_zero p)]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_neg]; ring
  · simp

include ha0 ha in
/-- **In the torus, `R_a` is `ζ ↦ -ζ`**: `Φ_a(R_a x) = -Φ_a(x)`. -/
theorem gwIsoT_Phi_Rsa (x : gwIsoT_Sa a) : gwIsoT_Phi a (gwIsoT_Rsa a x) = -gwIsoT_Phi a x := by
  rcases x with p | z
  · change gwIsoT_kap _ (gwIsoT_coord a (Sum.inl (gwIsoT_Rcore p))) = _
    rw [gwIsoT_coord_Rcore, gwIsoT_kap_neg]
    rfl
  · change gwIsoT_kap _ (glLength a - z.1.1 + 1, (glTwist a : S1) - z.2) =
      -gwIsoT_kap _ (z.1.1 + 1, z.2)
    rw [← gwIsoT_kap_neg, ← gwIsoT_kap_period (gwIsoT_P a) (-(z.1.1 + 1, z.2)),
      gwIsoT_P_L ha0 ha]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_neg]; ring
    · change (glTwist a : S1) - z.2 = -z.2 + (glTwist a : S1); abel

end Phi

/-! ## 4. `R_a` as an automorphism of the noded Riemann surface `S_a` -/

section Iso

variable {a : ℂ} (ha0 : a ≠ 0) (ha : ‖a‖ < 1 / 2)

local notation "Sa" => GwIsoTT (gwIsoT_e ha0 ha)

/-- **`R_a` as a diffeomorphism of `S_a`**: `Φ_a⁻¹ ∘ (-) ∘ Φ_a`. -/
def gwIsoT_Rdiffeo : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) Sa Sa ∞ :=
  (gwIsoTT_diffeo (gwIsoT_e ha0 ha)).trans
    ((gwIsoT_neg_diffeo (gwIsoT_P a)).trans (gwIsoTT_diffeo (gwIsoT_e ha0 ha)).symm)

lemma gwIsoT_Rdiffeo_apply (x : Sa) : gwIsoT_Rdiffeo ha0 ha x = gwIsoT_Rsa a x := by
  change (gwIsoT_e ha0 ha).symm (-(gwIsoT_e ha0 ha x)) = gwIsoT_Rsa a x
  rw [Equiv.symm_apply_eq]
  exact (gwIsoT_Phi_Rsa ha0 ha x).symm

/-- **The derivative of `R_a` is `-1`** in the charts. -/
theorem gwIsoT_Rdiffeo_mfderiv (x : Sa) :
    mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_Rdiffeo ha0 ha) x = gwIsoT_mulL (-1) := by
  have hd : ∀ {M N : Type} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold 𝓘(ℝ, E2) ∞ M]
      [TopologicalSpace N] [ChartedSpace E2 N] [IsManifold 𝓘(ℝ, E2) ∞ N]
      (d : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) M N ∞) (y : M),
      MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) d y :=
    fun d y => (d.contMDiff y).mdifferentiableAt (by simp)
  rw [gwIsoT_Rdiffeo, Diffeomorph.coe_trans, Diffeomorph.coe_trans,
    mfderiv_comp x ((hd _ _).comp _ (hd _ _)) (hd _ _), mfderiv_comp _ (hd _ _) (hd _ _),
    gwIsoTT_mfderiv, gwIsoTT_mfderiv_symm, gwIsoT_neg_mfderiv]
  rfl

/-- **`R_a` is holomorphic.** -/
theorem gwIsoT_Rdiffeo_holo (x : Sa) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_Rdiffeo ha0 ha) x).comp
        ((gwIsoTT_j (gwIsoT_e ha0 ha)).J x) =
      ((gwIsoTT_j (gwIsoT_e ha0 ha)).J (gwIsoT_Rdiffeo ha0 ha x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (gwIsoT_Rdiffeo ha0 ha) x) := by
  rw [gwIsoT_Rdiffeo_mfderiv, gwIsoTT_j_apply, gwIsoTT_j_apply]
  exact gwIsoT_mulL_Jc _

/-- **`R_a` as an automorphism of the noded Riemann surface `S_a`** (`gwIsoT_surf`): a
holomorphic diffeomorphism keeping the marked point `e₀`. -/
def gwIsoT_Rn : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0 ha) where
  φ := gwIsoT_Rdiffeo ha0 ha
  holo := gwIsoT_Rdiffeo_holo ha0 ha
  marked _ := by
    exact (gwIsoT_Rdiffeo_apply ha0 ha (gwIsoT_mark a)).trans gwIsoT_Rsa_mark
  nodes := by
    change Sym2.map _ '' (∅ : Set (Sym2 Sa)) = ∅
    exact image_empty _

lemma gwIsoT_Rn_apply (x : (gwIsoT_surf ha0 ha).S) :
    (gwIsoT_Rn ha0 ha).φ x = gwIsoT_Rsa a x :=
  gwIsoT_Rdiffeo_apply ha0 ha x

/-- **`R_a` is not the identity.** -/
theorem gwIsoT_Rn_ne_refl : gwIsoT_Rn ha0 ha ≠ NodalSurface.Iso.refl _ := by
  intro h
  have h1 := congrArg (fun φ : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0 ha) =>
    φ.φ (Sum.inr (⟨0, le_refl _, by linarith [four_lt_glLength ha0 ha]⟩, (0 : S1)) :
      gwIsoT_Sa a)) h
  exact gwIsoT_Rsa_ne ha0 ha 0 ((gwIsoT_Rn_apply ha0 ha _).symm.trans h1)

/-- **`R_a` is an involution.** -/
theorem gwIsoT_Rn_invol (x : (gwIsoT_surf ha0 ha).S) :
    (gwIsoT_Rn ha0 ha).φ ((gwIsoT_Rn ha0 ha).φ x) = x := by
  rw [gwIsoT_Rn_apply, gwIsoT_Rn_apply]
  exact gwIsoT_Rsa_Rsa x

/-- **The action of `ℤ/2 = {1, R}` on `S_a`.** -/
def gwIsoT_dIso (g : Multiplicative (ZMod 2)) : (gwIsoT_surf ha0 ha).Iso (gwIsoT_surf ha0 ha) :=
  if Multiplicative.toAdd g = 0 then NodalSurface.Iso.refl _ else gwIsoT_Rn ha0 ha

/-- **On the core, the action of `ℤ/2` on `S_a` is that on `sphereNode`** (`gwIso_dom`). -/
theorem gwIsoT_dIso_core (g : Multiplicative (ZMod 2)) (p : gwIsoT_Core) :
    ∃ hp : ¬ nodeSa_disc (gwIso_dom g p.1) ∧ ¬ nodeSa_disc (gwIso_R (gwIso_dom g p.1)),
      (gwIsoT_dIso ha0 ha g).φ (Sum.inl p : gwIsoT_Sa a) = Sum.inl ⟨gwIso_dom g p.1, hp⟩ := by
  unfold gwIsoT_dIso gwIso_dom
  split_ifs with h
  · exact ⟨p.2, rfl⟩
  · exact ⟨(gwIsoT_Rcore p).2, gwIsoT_Rn_apply ha0 ha _⟩

end Iso

/-- **Witness**: at `a = 1/4`, `R` descends to an automorphism `R_{1/4} ≠ 1` of `S_{1/4}`
keeping `e₀`, with `Φ ∘ R_{1/4} = -Φ`. -/
theorem gwIsoT_R_witness :
    ∃ (h0 : (1 / 4 : ℂ) ≠ 0) (h : ‖(1 / 4 : ℂ)‖ < 1 / 2) (φ : (gwIsoT_surf h0 h).Iso
      (gwIsoT_surf h0 h)), φ ≠ NodalSurface.Iso.refl _ ∧
      (∀ x, φ.φ (φ.φ x) = x) ∧ (∀ x, gwIsoT_Phi _ (φ.φ x) = -gwIsoT_Phi _ x) ∧
      φ.φ ((gwIsoT_surf h0 h).marked 0) = (gwIsoT_surf h0 h).marked 0 :=
  ⟨gwIsoT_quarter_ne, gwIsoT_norm_quarter, gwIsoT_Rn _ _, gwIsoT_Rn_ne_refl _ _,
    gwIsoT_Rn_invol _ _, fun x => by
      rw [gwIsoT_Rn_apply]; exact gwIsoT_Phi_Rsa gwIsoT_quarter_ne gwIsoT_norm_quarter x,
    (gwIsoT_Rn _ _).marked 0⟩

end GWMemoir
