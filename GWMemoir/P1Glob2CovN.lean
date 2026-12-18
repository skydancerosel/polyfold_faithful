import GWMemoir.P1Glob2Cover
import GWMemoir.P1NCRKer
import GWMemoir.P1NCROnto
import GWMemoir.P1MobCompMRd

/-!
# The ghost-bubble chart at a given centre reaches the nearby configurations of its stratum

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §3.1 (pp. 66–68: the chart
`(a, η) ↦ (S_a, M_c ∘ ⊕_a exp_{u₀}(η))` of a stratum `D_{ij}`, `η ∈ E_{u₀}`) and Theorem 1.12
(p. 9: the evaluation maps), for three marked points, degree `1` and `Q = ℙ¹ = S²`.

The chart `N_s(c)` at the centre `c` takes the values `(c₀, c₂, c₂)` at its centre (main label,
ghost labels).  Here, for a given centre `c`, it is shown to take every value
`(X, Y, Y)` with `X` near `c₀` and `Y` near `c₂`, over `a = 0`.

The point is the holomorphic fields of `E_{u₀}` (`p1ncK`, `GWMemoir.P1NCROnto`): quadratic
fields of the main sphere vanishing at `σ = e₁`, constant on the ghost; they are the
infinitesimal Möbius motions keeping `e₁`.  The evaluation `x ↦ (η_x(e₀), η_x(node))` is a linear
isomorphism `p1ncK ≅ T_{e₀}S² × T_{e₂}S²` (`p1ncKEv_injective`, `p1ncKEv_surjective`), so its
inverse `v ↦ x(v)` is a continuous linear map `ℝ² × ℝ² → E_{u₀}` (finite dimension).  The values
of the object at `(0, x(v))` are `M_c(ex_{e₀} v₀)` at the main label and `M_c(ex_{e₂} v₂)` at
the two ghost labels (the field is the constant `η(node) = v₂` on the ghost).  With
`v₀ = ex_{e₀}⁻¹(M_c⁻¹ X)`, `v₂ = ex_{e₂}⁻¹(M_c⁻¹ Y)` (`p1NLocInv`, continuous near the base point
with value `0` there) the point `(0, x(v))` lies in `O_r` for `(X, Y)` near `(c₀, c₂)`.

## Main results

* `p1gnKEquiv`, `p1gnX`, `continuous_p1gnX`: the inverse of the evaluation on `p1ncK`;
* `p1gnX_eta_main`, `p1gnX_eta_ghost`: the section of `x(v)` at `e₀` and on the ghost;
* **`p1gn_ev`**: `p1nfEv s c (x(v)) i` is `M_c(ex_{e₀} v₀)` at the main label and
  `M_c(ex_{e₂} v₂)` at the ghost labels;
* `p1gnO`: the point `(0, x)` of `O_r` for `‖x‖ < r`;
* **`p1gn_local`**: for every centre `c`, radius `r` (`P1NFRad`, `P1NPSig`) and stratum `s`, for
  all `(X, Y)` near `(c₀, c₂)` some object of the uniformizer `p1npUnif` takes the value `X` at
  the main label `p1NMain s` and `Y` at the two other labels.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric
open Polyfold Polyfold.GroupoidalCategory

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-! ## 1. The inverse of a local addition near its base point -/

/-- The image `S² ∖ {-c(q)}` of `ex_q` is open. -/
lemma p1gn_isOpen_img (q : S2) : IsOpen (p1NLocImg q) := by
  have hc : Continuous fun y : S2 => 1 + inner ℝ (p1lCen q) (y : E3) :=
    continuous_const.add (continuous_const.inner continuous_subtype_val)
  exact isOpen_ne_fun hc continuous_const

/-- The base point lies in the image of `ex_q`. -/
lemma p1gn_mem_img (q : S2) : q ∈ p1NLocImg q := p1lCen_ne q

/-- **`ex_q⁻¹` is continuous at `q`**, with value `0` there. -/
lemma p1gn_continuousAt_inv (q : S2) : ContinuousAt (p1NLocInv q) q :=
  (continuousOn_p1NLocInv q).continuousAt ((p1gn_isOpen_img q).mem_nhds (p1gn_mem_img q))

/-! ## 2. The holomorphic fields of `E_{u₀}` with prescribed values -/

section Fields

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hδ : δ 0 < 2 * Real.pi)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The evaluation `p1ncK ≅ ℝ² × ℝ²`** at `e₀` and at the nodal point of the main sphere. -/
def p1gnKEquiv : p1ncK hA δ h0 hmono hD ≃ₗ[ℝ] E2 × E2 :=
  LinearEquiv.ofBijective (p1ncKEv hA δ h0 hmono hD)
    ⟨p1ncKEv_injective hA δ h0 hmono hD, p1ncKEv_surjective hA δ h0 hmono hD hδ⟩

/-- **The holomorphic field `x(v)` of `E_{u₀}`** with `η(e₀) = v₀` and `η(node) = v₂`, as a
linear map. -/
def p1gnXL : (E2 × E2) →ₗ[ℝ] EU 0 :=
  (p1ncK hA δ h0 hmono hD).subtype ∘ₗ (p1gnKEquiv hA δ h0 hmono hD hδ).symm.toLinearMap

/-- The field `x(v)`. -/
def p1gnX (v : E2 × E2) : EU 0 := p1gnXL hA δ h0 hmono hD hδ v

lemma continuous_p1gnX : Continuous (p1gnX hA δ h0 hmono hD hδ) :=
  LinearMap.continuous_of_finiteDimensional (p1gnXL hA δ h0 hmono hD hδ)

lemma p1gnX_zero : p1gnX hA δ h0 hmono hD hδ 0 = 0 := map_zero (p1gnXL hA δ h0 hmono hD hδ)

lemma p1gnX_mem (v : E2 × E2) : p1gnX hA δ h0 hmono hD hδ v ∈ p1ncK hA δ h0 hmono hD :=
  ((p1gnKEquiv hA δ h0 hmono hD hδ).symm v).2

lemma p1gnX_ev (v : E2 × E2) :
    (p1NEta hA δ h0 hmono hD (p1gnX hA δ h0 hmono hD hδ v) (Sum.inl (pt 0)),
      p1NEta hA δ h0 hmono hD (p1gnX hA δ h0 hmono hD hδ v) (Sum.inl (pt 2))) = v :=
  (p1gnKEquiv hA δ h0 hmono hD hδ).apply_symm_apply v

/-- The section of `x(v)` at `e₀` is `v₀`. -/
lemma p1gnX_eta_main (v : E2 × E2) :
    p1NEta hA δ h0 hmono hD (p1gnX hA δ h0 hmono hD hδ v) (Sum.inl (pt 0)) = v.1 :=
  congrArg Prod.fst (p1gnX_ev hA δ h0 hmono hD hδ v)

/-- **On the ghost the section of `x(v)` is the constant `v₂`.** -/
lemma p1gnX_eta_ghost (v : E2 × E2) (y : S2) :
    p1NEta hA δ h0 hmono hD (p1gnX hA δ h0 hmono hD hδ v) (Sum.inr y) = v.2 := by
  have hK := (mem_p1ncK hA δ h0 hmono hD).1 (p1gnX_mem hA δ h0 hmono hD hδ v)
  have hm := (p1NEta_spec hA δ h0 hmono hD (p1gnX hA δ h0 hmono hD hδ v)).2.1
  have hm' : p1NEta hA δ h0 hmono hD (p1gnX hA δ h0 hmono hD hδ v) (Sum.inl (pt 2)) =
      p1NEta hA δ h0 hmono hD (p1gnX hA δ h0 hmono hD hδ v) (Sum.inr (pt 2)) :=
    hm (Sum.inl (pt 2)) (Sum.inr (pt 2)) rfl
  rw [hK.2.2 y, ← hm']
  exact congrArg Prod.snd (p1gnX_ev hA δ h0 hmono hD hδ v)

/-- **The evaluation of the chart at `x(v)`**: `M_c(ex_{e₀} v₀)` at the main label and
`M_c(ex_{e₂} v₂)` at the two ghost labels. -/
theorem p1gn_ev (s : Fin 3) (c : p1Conf3) (v : E2 × E2) (i : Fin 3) :
    p1nfEv hA δ h0 hmono hD s c (p1gnX hA δ h0 hmono hD hδ v) i =
      if i = p1NMain s then p1Mob c (p1NLoc.ex ⟨pt 0, v.1⟩)
      else p1Mob c (p1NLoc.ex ⟨pt 2, v.2⟩) := by
  rcases p1nf_label_cases s i with rfl | rfl | rfl
  · rw [if_pos rfl, p1nfEv_main]
    change p1Mob c (p1NLoc.ex ⟨pt 0, p1NEta hA δ h0 hmono hD
      (p1gnX hA δ h0 hmono hD hδ v) (Sum.inl (pt 0))⟩) = _
    rw [p1gnX_eta_main]
  · rw [if_neg (p1ccn_ghost_ne_main s 0), p1nfEv_ghost0]
    change p1Mob c (p1NLoc.ex ⟨pt 2, p1NEta hA δ h0 hmono hD
      (p1gnX hA δ h0 hmono hD hδ v) (Sum.inr (pt 0))⟩) = _
    rw [p1gnX_eta_ghost]
  · rw [if_neg (p1ccn_ghost_ne_main s 1), p1nfEv_ghost1]
    change p1Mob c (p1NLoc.ex ⟨pt 2, p1NEta hA δ h0 hmono hD
      (p1gnX hA δ h0 hmono hD hδ v) (Sum.inr (pt 1))⟩) = _
    rw [p1gnX_eta_ghost]

end Fields

/-! ## 3. The chart reaches the nearby configurations of its stratum -/

section Local

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (hD : P1NDense hA δ h0 hmono)
  (hG : GlueCharts A) (hσ : P1NSigDisc A) (hδ0 : 0 < δ 0) {β : ℝ → ℝ} (hβ : IsCutoff β)

local notation "EU" => p1NEuSc hA δ h0 hmono hD

/-- **The point `(0, x)` of `O_r`**, for `‖x‖ < r`. -/
def p1gnO {r : ℝ} (x : EU 0) (hx : ‖x‖ < r) : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r :=
  ⟨((0 : ℂ), x), (mem_p1NO hA δ h0 hmono hD hG hσ hδ0 hβ).2
    ⟨by rw [norm_zero]; exact saA1_pos hG, p1NProj_zero hA δ h0 hmono hD hG hσ hβ x, hx⟩⟩

variable (s : Fin 3) {c : p1Conf3} {r : ℝ} (h : P1NFRad hA δ h0 hmono hD c r)
  (hS : P1NPSig hA δ h0 hmono hD r) (h1 : ∀ j, A.s0 j = 1)

/-- **The chart `N_s(c)` reaches the configurations of its stratum near its centre**: for all
`(X, Y)` near `(c₀, c₂)` there is an object of the uniformizer, over `a = 0`, with the value `X`
at the main label `p1NMain s` and `Y` at the two ghost labels. -/
theorem p1gn_local (hδ : δ 0 < 2 * Real.pi) :
    ∀ᶠ q : S2 × S2 in 𝓝 (p1Pt c 0, p1Pt c 2),
      ∃ z : (p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).O, ∀ i,
        ((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1.u
          (((p1npUnif hA δ h0 hmono hD hG hσ hδ0 hβ s h hS h1).obj z).1.dom.marked i) =
          if i = p1NMain s then q.1 else q.2 := by
  set M := p1MobInv c with hM
  have hMc : Continuous M := (contMDiff_p1MobInv_left c).continuous
  -- the targets before `M_c`, and the vectors
  set V : S2 × S2 → E2 × E2 := fun q => (p1NLocInv (pt 0) (M q.1), p1NLocInv (pt 2) (M q.2))
    with hV
  have hM0 : M (p1Pt c 0) = pt 0 := p1MobInv_eval c 0
  have hM2 : M (p1Pt c 2) = pt 2 := p1MobInv_eval c 2
  have hVc : ContinuousAt V (p1Pt c 0, p1Pt c 2) := by
    refine ContinuousAt.prodMk ?_ ?_
    · refine ContinuousAt.comp (g := p1NLocInv (pt 0)) ?_
        (hMc.continuousAt.comp continuous_fst.continuousAt)
      change ContinuousAt (p1NLocInv (pt 0)) (M (p1Pt c 0))
      rw [hM0]; exact p1gn_continuousAt_inv (pt 0)
    · refine ContinuousAt.comp (g := p1NLocInv (pt 2)) ?_
        (hMc.continuousAt.comp continuous_snd.continuousAt)
      change ContinuousAt (p1NLocInv (pt 2)) (M (p1Pt c 2))
      rw [hM2]; exact p1gn_continuousAt_inv (pt 2)
  have hV0 : V (p1Pt c 0, p1Pt c 2) = 0 := by
    simp only [hV, hM0, hM2, p1NLocInv_self, Prod.mk_zero_zero]
  have hX : ContinuousAt (fun q => p1gnX hA δ h0 hmono hD hδ (V q)) (p1Pt c 0, p1Pt c 2) :=
    (continuous_p1gnX hA δ h0 hmono hD hδ).continuousAt.comp hVc
  have e1 : ∀ᶠ q in 𝓝 (p1Pt c 0, p1Pt c 2), ‖p1gnX hA δ h0 hmono hD hδ (V q)‖ < r := by
    have := hX.eventually (Metric.ball_mem_nhds _ h.pos)
    beta_reduce at this
    rw [hV0, p1gnX_zero] at this
    filter_upwards [this] with q hq
    rwa [dist_zero_right] at hq
  have e2 : ∀ᶠ q in 𝓝 (p1Pt c 0, p1Pt c 2), M q.1 ∈ p1NLocImg (pt 0) := by
    have hc : ContinuousAt (fun q : S2 × S2 => M q.1) (p1Pt c 0, p1Pt c 2) :=
      hMc.continuousAt.comp continuous_fst.continuousAt
    refine hc.eventually ((p1gn_isOpen_img (pt 0)).mem_nhds ?_)
    change M (p1Pt c 0) ∈ _
    rw [hM0]; exact p1gn_mem_img _
  have e3 : ∀ᶠ q in 𝓝 (p1Pt c 0, p1Pt c 2), M q.2 ∈ p1NLocImg (pt 2) := by
    have hc : ContinuousAt (fun q : S2 × S2 => M q.2) (p1Pt c 0, p1Pt c 2) :=
      hMc.continuousAt.comp continuous_snd.continuousAt
    refine hc.eventually ((p1gn_isOpen_img (pt 2)).mem_nhds ?_)
    change M (p1Pt c 2) ∈ _
    rw [hM2]; exact p1gn_mem_img _
  filter_upwards [e1, e2, e3] with q hr hq1 hq2
  refine ⟨ULift.up (p1gnO hA δ h0 hmono hD hG hσ hδ0 hβ _ hr), fun i => ?_⟩
  change (p1nfObj s h (p1gnO hA δ h0 hmono hD hG hσ hδ0 hβ _ hr)).u
    ((p1nfObj s h (p1gnO hA δ h0 hmono hD hG hσ hδ0 hβ _ hr)).dom.marked i) = _
  rw [p1nfObj_ev]
  change p1nfEv hA δ h0 hmono hD s c (p1gnX hA δ h0 hmono hD hδ (V q)) i = _
  rw [p1gn_ev]
  split_ifs
  · change p1Mob c (p1NLoc.ex ⟨pt 0, p1NLocInv (pt 0) (M q.1)⟩) = q.1
    rw [p1NLoc_ex_inv hq1]
    exact p1Mob_p1MobInv c q.1
  · change p1Mob c (p1NLoc.ex ⟨pt 2, p1NLocInv (pt 2) (M q.2)⟩) = q.2
    rw [p1NLoc_ex_inv hq2]
    exact p1Mob_p1MobInv c q.2

end Local

end GWMemoir
