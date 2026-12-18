import GWMemoir.P1Cls5
import GWMemoir.NTFillDisc

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: the holomorphic objects of the charts
over the small diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Proposition 3.12 (p. 69) and Remark 4.10: the objects of the charts at `D₁₂₃` over `a = 0` and of
the corner charts over `a₁ = 0` which are `jStd`-holomorphic are in the normal forms of
`GWMemoir.P1Cls4`, under the `C⁰` conditions of `p1cls_two_nf` (the main component close to a
Möbius map, each ghost component missing a point), as `p1cls_N0_nf` for the ghost-bubble charts.

## Main results

* **`p1cls_T0_nf`**: for every holomorphic automorphism `Φ` there is `ε > 0` such that every
  holomorphic object `(p1TripDom0F λ κ, u)` over `a = 0` (the object `p1toObj0` with `σ₁, σ₂`
  forgotten) with `u` differentiable on both spheres, `d(u(y, main), Φ(y)) < ε` and `u` missing
  a point on the ghost is in the normal form `P1ClsTNF λ κ` with `c = (u(e₀), u(e₁), u(e₂))` read
  on the main sphere;
* **`p1cls_TripObjF_nf`**: hence the holomorphic objects `p1TripObjF h hR x` of the charts at
  `D₁₂₃` over `a = 0`, under the same conditions;
* **`p1cls_C01_nf`**: the same for the objects `(p1CDom01F τ_m a₂, u)` of type `01`, in the normal
  form `P1ClsC01NF`;
* **`p1cls_chain_nf`**: for the objects `(chain3Dom τ_m, u)` of type `00`: `u` differentiable on
  the three spheres, close to `Φ` on the main sphere, each ghost missing a point; then `u` is
  `M_c ∘ c.fold`, the normal form `P1ClsCNF`;
* **`p1cls_CObjF_nf`**: hence the holomorphic objects `p1CObjF hR hβ q τ_m` of the corner charts
  over `a₁ = 0` are in the corner normal form `P1ClsC0NF` over `a₁ = 0`;
* witnesses: `p1cls_chain_nf_hyps` (the centre `M_c ∘ c.fold` meets the hypotheses of
  `p1cls_chain_nf`); the hypotheses of `p1cls_T0_nf` and `p1cls_C01_nf` are those of
  `p1cls_two_nf`, met by `u_c` (`p1cls_two_nf_hyps`).
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace GWMemoir

open Neck (IsCutoff)

/-- An equality of stable maps gives an equality of the forgetful stable maps. -/
lemma p1cls_forget_congr {m n k : ℕ} {δ : ℝ} (ι : Fin n ↪ Fin m) {α β : StableMap omS2 m k δ}
    (e : α = β)
    (hα : ∀ x, (α.dom.forgetMarked ι).IsUnstableComponent x → 0 < α.dom.area omS2 α.u x) :
    ∃ hβ, α.forgetMarked ι hα = β.forgetMarked ι hβ := by
  subst e; exact ⟨hα, rfl⟩

/-! ## 1. The charts at `D₁₂₃` over `a = 0` -/

section T

/-- **The holomorphic objects over `a = 0` at `D₁₂₃` are in normal form** (`p1cls_T0_nf`). -/
theorem p1cls_T0_nf (Φ : HolAutS2) : ∃ ε > 0, ∀ {l κ : ℂ} (h : P1TripLam l κ) (d : ℝ)
    (u : S22 → S2) (hr : P1NReg0 d u) (har : P1NArea0 u) hst,
    ((p1toObj0 h d u hr har).forgetMarked p1TripLab hst).IsHolomorphic jStd →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inl) y) →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inr) y) →
    (∀ y, dist (u (Sum.inl y)) (Φ.φ y) < ε) → (∃ p₀, ∀ y, u (Sum.inr y) ≠ p₀) →
      ∃ hc : p1clsTrip (u ∘ Sum.inl) ∈ p1Conf3,
        P1ClsTNF ((p1toObj0 h d u hr har).forgetMarked p1TripLab hst) l κ h
          ⟨p1clsTrip (u ∘ Sum.inl), hc⟩ := by
  obtain ⟨ε, hε, H⟩ := p1cls_two_nf Φ
  refine ⟨ε, hε, fun {l κ} h d u hr har hst hhol hdl hdr hcl hgh => ?_⟩
  obtain ⟨hc, hu⟩ := H u hdl hdr (fun x => hhol x) hr.matching hcl hgh
  exact ⟨hc, NodalSurface.Iso.refl _, fun x => (congrFun hu x).symm⟩

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} {hA : IsStdNeck A}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {hD : P1NDense hA δ h0 hmono}
  {hG : GlueCharts A} {hσ : P1NSigDisc A} {hδ0 : 0 < δ 0} {β : ℝ → ℝ} {hβ : IsCutoff β}

/-- **The holomorphic objects of the charts at `D₁₂₃` over `a = 0` are in normal form**
(`p1cls_TripObjF_nf`): for every holomorphic automorphism `Φ` there is `ε > 0` such that the
object `p1TripObjF h hR x` at a point `x = (0, η)`, with map `u = M_c ∘ exp_{u₀}(η)`, is in the
normal form `P1ClsTNF λ κ` with `c' = (u(e₀), u(e₁), u(e₂))` on the main sphere when it is
holomorphic, `u` is differentiable on both spheres, `d(u(y, main), Φ(y)) < ε` and `u` misses a
point on the ghost. -/
theorem p1cls_TripObjF_nf (Φ : HolAutS2) : ∃ ε > 0, ∀ {l κ : ℂ} (h : P1TripLam l κ)
    {c : p1Conf3} {r : ℝ} (hR : P1NFRad hA δ h0 hmono hD c r)
    (x : p1NO hA δ h0 hmono hD hG hσ hδ0 hβ r), x.1.1 = 0 →
    (p1TripObjF h hR x).IsHolomorphic jStd →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) ∘ Sum.inl) y) →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) ∘ Sum.inr) y) →
    (∀ y, dist (p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inl y)) (Φ.φ y) < ε) →
    (∃ p₀, ∀ y, p1NMap0 p1NLoc c (p1NEta hA δ h0 hmono hD x.1.2) (Sum.inr y) ≠ p₀) →
      ∃ c' : p1Conf3, P1ClsTNF (p1TripObjF h hR x) l κ h c' := by
  obtain ⟨ε, hε, H⟩ := p1cls_T0_nf Φ
  refine ⟨ε, hε, fun {l κ} h {c r} hR x ha0 hhol hdl hdr hcl hgh => ?_⟩
  obtain ⟨hst, e⟩ := p1cls_forget_congr p1TripLab (p1TripObj_of_zero h hR x ha0)
    (p1TripObj_forget_stable h hR x)
  have e' : p1TripObjF h hR x = _ := e
  rw [e'] at hhol ⊢
  obtain ⟨hc, hnf⟩ := H h _ _ _ _ hst hhol hdl hdr hcl hgh
  exact ⟨_, hnf⟩

end T

/-! ## 2. The corner charts over `a₁ = 0` -/

section C01

/-- **The holomorphic objects of type `01` are in normal form** (`p1cls_C01_nf`). -/
theorem p1cls_C01_nf (Φ : HolAutS2) : ∃ ε > 0, ∀ (m : Fin 3) {a₂ : ℂ} (h0 : a₂ ≠ 0)
    (ha : ‖a₂‖ < 1 / 2) (d : ℝ) (u : S22 → S2) (hr : P1NReg0 d u) (har : P1NArea0 u) hst,
    ((p1NObjM d u (p1cdZ01 (nodeSa_c a₂)) (p1cdAdm01 (p1cdPar_c h0 ha)) hr har).forgetMarked
      (p1cdLab (p1cdTau m)) hst).IsHolomorphic jStd →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inl) y) →
    (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ Sum.inr) y) →
    (∀ y, dist (u (Sum.inl y)) (Φ.φ y) < ε) → (∃ p₀, ∀ y, u (Sum.inr y) ≠ p₀) →
      ∃ hc : p1clsTrip (u ∘ Sum.inl) ∈ p1Conf3,
        P1ClsC01NF ((p1NObjM d u (p1cdZ01 (nodeSa_c a₂)) (p1cdAdm01 (p1cdPar_c h0 ha)) hr
          har).forgetMarked (p1cdLab (p1cdTau m)) hst) m a₂ h0 ha
          ⟨p1clsTrip (u ∘ Sum.inl), hc⟩ := by
  obtain ⟨ε, hε, H⟩ := p1cls_two_nf Φ
  refine ⟨ε, hε, fun m {a₂} h0 ha d u hr har hst hhol hdl hdr hcl hgh => ?_⟩
  obtain ⟨hc, hu⟩ := H u hdl hdr (fun x => hhol x) hr.matching hcl hgh
  exact ⟨hc, NodalSurface.Iso.refl _, fun x => (congrFun hu x).symm⟩

end C01

section Chain

/-- The nodes of the chain. -/
lemma p1cls_chain_node0 :
    s(NTSph.comp chain3.k 0 (pt 2), NTSph.comp chain3.k 1 (pt 2)) ∈ chain3.X.nodes := by
  rw [chain3_nodes]; exact Or.inl rfl

lemma p1cls_chain_node1 :
    s(NTSph.comp chain3.k 1 (-pt 2), NTSph.comp chain3.k 2 (pt 2)) ∈ chain3.X.nodes := by
  rw [chain3_nodes]; exact Or.inr rfl

/-- **Holomorphic maps on the chain near a centre are centres** (`p1cls_chain_two`): for every
holomorphic automorphism `Φ` of `S²` there is `ε > 0` such that every `u : chain3 → S²`,
differentiable on the three spheres, with `∂̄_{jStd} u = 0`, matching at the two nodes, within `ε`
of `Φ` on the main sphere and missing a point on each ghost, is `M_c ∘ c.fold` for
`c = (u(e₀), u(e₁), u(e₂))` read on the main sphere. -/
theorem p1cls_chain_two (Φ : HolAutS2) : ∃ ε > 0, ∀ u : chain3.X.S → S2,
    (∀ v y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ NTSph.comp chain3.k v) y) →
    (∀ x, chain3.X.dbar jStd u x = 0) →
    u (NTSph.comp chain3.k 0 (pt 2)) = u (NTSph.comp chain3.k 1 (pt 2)) →
    u (NTSph.comp chain3.k 1 (-pt 2)) = u (NTSph.comp chain3.k 2 (pt 2)) →
    (∀ y, dist (u (NTSph.comp chain3.k 0 y)) (Φ.φ y) < ε) →
    (∀ v : Fin (chain3.k + 1), v ≠ 0 → ∃ p₀, ∀ y, u (NTSph.comp chain3.k v y) ≠ p₀) →
      ∃ hc : p1clsTrip (u ∘ NTSph.comp chain3.k 0) ∈ p1Conf3,
        ∀ x, u x = p1Mob ⟨p1clsTrip (u ∘ NTSph.comp chain3.k 0), hc⟩ (ntCentre3.fold x) := by
  obtain ⟨ε, hε, H⟩ := p1cls_mob_near Φ
  refine ⟨ε, hε, fun u hd hcr hm0 hm1 hcl hgh => ?_⟩
  have hcrv : ∀ v, sphere3.dbar jStd (u ∘ NTSph.comp chain3.k v) = 0 := fun v => funext fun y =>
    (ntFi_dbar_comp u v y).symm.trans (hcr _)
  obtain ⟨hc, hl⟩ := H _ (hd 0) (hcrv 0) hcl
  set c : p1Conf3 := ⟨p1clsTrip (u ∘ NTSph.comp chain3.k 0), hc⟩
  have hconst : ∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y y',
      u (NTSph.comp chain3.k v y) = u (NTSph.comp chain3.k v y') := fun v hv y y' => by
    obtain ⟨p₀, hp⟩ := hgh v hv
    exact p1cls_const_of_ne (hd v) (hcrv v) (p₀ := p₀) hp y y'
  have hc2 : u (NTSph.comp chain3.k 0 (pt 2)) = p1Pt c 2 := by
    have := congrFun hl (pt 2)
    rw [comp_apply] at this
    rw [this, p1Mob_eval]
  have hg1 : ∀ y, u (NTSph.comp chain3.k 1 y) = p1Pt c 2 := fun y => by
    rw [hconst 1 (by decide) y (pt 2), ← hm0, hc2]
  have hg2 : ∀ y, u (NTSph.comp chain3.k 2 y) = p1Pt c 2 := fun y => by
    rw [hconst 2 (by decide) y (pt 2), ← hm1, hg1]
  refine ⟨hc, fun x => ?_⟩
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  by_cases hv : v = 0
  · subst hv
    have hu : ∀ w, ntCentre3.u 0 w = w := fun w =>
      congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) w
    rw [ntCentre3.fold_comp_apply, hu]
    exact congrFun hl z
  · rw [ntCentre3.fold_ghost (p1cls_notMem_main hv), p1Mob_eval]
    fin_cases v
    · exact absurd rfl hv
    · exact hg1 z
    · exact hg2 z

/-- **The holomorphic objects of type `00` are in the chain normal form** (`p1cls_chain_nf`). -/
theorem p1cls_chain_nf (Φ : HolAutS2) : ∃ ε > 0, ∀ (m : Fin 3) (d : ℝ) (u : chain3.X.S → S2)
    (hr : NTOCReg (T := chain3) d u) (har : P1coArea00 u),
    (p1CObj00F (p1cdTau m) d u hr har).IsHolomorphic jStd →
    (∀ v y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (u ∘ NTSph.comp chain3.k v) y) →
    (∀ y, dist (u (NTSph.comp chain3.k 0 y)) (Φ.φ y) < ε) →
    (∀ v : Fin (chain3.k + 1), v ≠ 0 → ∃ p₀, ∀ y, u (NTSph.comp chain3.k v y) ≠ p₀) →
      ∃ hc : p1clsTrip (u ∘ NTSph.comp chain3.k 0) ∈ p1Conf3,
        P1ClsCNF (p1CObj00F (p1cdTau m) d u hr har) m
          ⟨p1clsTrip (u ∘ NTSph.comp chain3.k 0), hc⟩ := by
  obtain ⟨ε, hε, H⟩ := p1cls_chain_two Φ
  refine ⟨ε, hε, fun m d u hr har hhol hd hcl hgh => ?_⟩
  obtain ⟨hc, hu⟩ := H u hd (fun x => hhol x) (hr.matching _ _ p1cls_chain_node0)
    (hr.matching _ _ p1cls_chain_node1) hcl hgh
  exact ⟨hc, NodalSurface.Iso.refl _, fun x => (hu x).symm⟩

/-- **The hypotheses of `p1cls_chain_two` are met** by the centre `M_c ∘ c.fold`, with `Φ = M_c`,
the ghosts missing `-c₂`. -/
theorem p1cls_chain_nf_hyps (c : p1Conf3) :
    (∀ v y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
      ((fun x => p1Mob c (ntCentre3.fold x)) ∘ NTSph.comp chain3.k v) y) ∧
    (∀ x, chain3.X.dbar jStd (fun x => p1Mob c (ntCentre3.fold x)) x = 0) ∧
    (∀ ε > (0 : ℝ), ∀ y, dist (p1Mob c (ntCentre3.fold (NTSph.comp chain3.k 0 y)))
      ((p1MobAut c).φ y) < ε) ∧
    (∀ v : Fin (chain3.k + 1), v ≠ 0 → ∀ y, p1Mob c (ntCentre3.fold (NTSph.comp chain3.k v y)) ≠
      -p1Pt c 2) := by
  have hu : ∀ w, ntCentre3.u 0 w = w := fun w =>
    congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) w
  have hsm : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun x => p1Mob c (ntCentre3.fold x)) :=
    (contMDiff_p1Mob_left c).comp ntCentre3.contMDiff_fold
  refine ⟨fun v y => ((hsm.comp (NTSph.contMDiff_comp chain3.k v)) y).mdifferentiableAt
    (by simp), fun x => ?_, fun ε hε y => ?_, fun v hv y => ?_⟩
  · obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
    rw [ntFi_dbar_comp]
    by_cases hv : v = 0
    · subst hv
      have e : ((fun x => p1Mob c (ntCentre3.fold x)) ∘ NTSph.comp chain3.k 0 : S2 → S2) =
          (p1MobAut c).φ := funext fun y => by
        simp only [comp_apply, ntCentre3.fold_comp_apply, hu]; rfl
      exact (congrArg (fun g : S2 → S2 => sphere3.dbar jStd g z) e).trans
        (congrFun (p1cls_mob_near_hyps (p1MobAut c)).2.1 z)
    · have e : ((fun x => p1Mob c (ntCentre3.fold x)) ∘ NTSph.comp chain3.k v : S2 → S2) =
          fun _ => p1Pt c 2 := funext fun y => by
        simp only [comp_apply, ntCentre3.fold_ghost (p1cls_notMem_main hv), p1Mob_eval]
      exact (congrArg (fun g : S2 → S2 => sphere3.dbar jStd g z) e).trans
        (congrFun (p1cls_dbar_const (p1Pt c 2)) z)
  · rw [ntCentre3.fold_comp_apply, hu]
    change dist (p1Mob c y) (p1Mob c y) < ε
    rw [dist_self]; exact hε
  · rw [ntCentre3.fold_ghost (p1cls_notMem_main hv), p1Mob_eval]
    exact (p1cls_const_of_ne_hyps (p1Pt c 2)).2.2 y

end Chain

/-! ## 3. The objects of the corner charts over `a₁ = 0` -/

section CObj

/-- **The holomorphic objects of the corner charts over `a₁ = 0` are in the corner normal form**
(`p1cls_CObjF_nf`): for every holomorphic automorphism `Φ` there is `ε > 0` such that the object
`p1CObjF hR hβ q τ_m` at `q = ((0, a₂), x)`, with map `u`, is in the corner normal form over
`a₁ = 0` (`P1ClsC0NF m a₂`) when it is holomorphic, `u` is differentiable on each sphere, within
`ε` of `Φ` on the main sphere, and misses a point on each ghost. -/
theorem p1cls_CObjF_nf (Φ : HolAutS2) : ∃ ε > 0, ∀ {C : NTChart chain3 ntCentre3} {κ : p1Conf3}
    {r : ℝ} (hR : P1coRad C κ r) {β : ℝ → ℝ} (hβ : IsCutoff β) (q : p1coO C r) (m : Fin 3),
    q.1.1.1 = 0 → (p1CObjF hR hβ q (p1cdTau m)).IsHolomorphic jStd →
    (q.1.1.2 = 0 →
      (∀ v y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1CMapE00 C κ q.1.2 ∘ NTSph.comp chain3.k v) y) ∧
      (∀ y, dist (p1CMapE00 C κ q.1.2 (NTSph.comp chain3.k 0 y)) (Φ.φ y) < ε) ∧
      (∀ v : Fin (chain3.k + 1), v ≠ 0 → ∃ p₀, ∀ y,
        p1CMapE00 C κ q.1.2 (NTSph.comp chain3.k v y) ≠ p₀)) →
    (q.1.1.2 ≠ 0 →
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1CMap01 C.L κ β q.1.1.2 (ntocEta C q.1.2) ∘ Sum.inl) y) ∧
      (∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2)
        (p1CMap01 C.L κ β q.1.1.2 (ntocEta C q.1.2) ∘ Sum.inr) y) ∧
      (∀ y, dist (p1CMap01 C.L κ β q.1.1.2 (ntocEta C q.1.2) (Sum.inl y)) (Φ.φ y) < ε) ∧
      (∃ p₀, ∀ y, p1CMap01 C.L κ β q.1.1.2 (ntocEta C q.1.2) (Sum.inr y) ≠ p₀)) →
      ∃ c' : p1Conf3, P1ClsC0NF (p1CObjF hR hβ q (p1cdTau m)) m q.1.1.2 c' := by
  obtain ⟨ε₁, hε₁, H1⟩ := p1cls_chain_nf Φ
  obtain ⟨ε₂, hε₂, H2⟩ := p1cls_C01_nf Φ
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun {C κ r} hR {β} hβ q m h₁ hhol H00 H01 => ?_⟩
  by_cases h₂ : q.1.1.2 = 0
  · obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau m)) (p1CObj_of_00 hR hβ q h₁ h₂)
      (p1CObj_forget hR hβ q (p1cdTau m))
    have e' : p1CObjF hR hβ q (p1cdTau m) = _ := e
    obtain ⟨hd, hcl, hgh⟩ := H00 h₂
    rw [e'] at hhol ⊢
    obtain ⟨hc, hnf⟩ := H1 m _ _ _ _ hhol hd (fun y => (hcl y).trans_le (min_le_left _ _)) hgh
    exact ⟨_, Or.inl ⟨h₂, hnf⟩⟩
  · obtain ⟨hst, e⟩ := p1cls_forget_congr (p1cdLab (p1cdTau m)) (p1CObj_of_01 hR hβ q h₁ h₂)
      (p1CObj_forget hR hβ q (p1cdTau m))
    have e' : p1CObjF hR hβ q (p1cdTau m) = _ := e
    obtain ⟨hdl, hdr, hcl, hgh⟩ := H01 h₂
    rw [e'] at hhol ⊢
    obtain ⟨hc, hnf⟩ := H2 m h₂ (p1co_half₂ q) _ _ _ _ hst hhol hdl hdr
      (fun y => (hcl y).trans_le (min_le_right _ _)) hgh
    exact ⟨_, Or.inr ⟨h₂, p1co_half₂ q, hnf⟩⟩

end CObj

end GWMemoir
