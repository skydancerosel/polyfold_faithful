import GWMemoir.P1Cls3
import GWMemoir.P1CornerKapA
import GWMemoir.P1CornerM0T0
import GWMemoir.P1CornerM0T2
import GWMemoir.P1TripObj

/-!
# Classification of the solutions of `Z̄_{0,3}(ℙ¹, [ℙ¹])`: normal forms over the small diagonal

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 1.12 (p. 9),
Proposition 3.12 (p. 69) and Remark 4.10, for genus `0`, three marked points, `Q = S² = ℙ¹`,
`J = jStd`: the solutions of degree `1` whose three marked values are equal, at the level of stable
maps.  All three marked points then lie on constant (ghost) components; the Möbius component carries
one node only.

## Normal forms

* `P1ClsTNF α λ κ h c`: `α` is isomorphic to `(p1TripDom0F λ κ, u_c)` (`h : κ ∈ Λ_λ`), the domain
  of the charts at `D₁₂₃` over `a = 0`: a main sphere with the node, a ghost with the three marked
  points `χ⁻¹(λ), -e₂, χ⁻¹(λκ)` and the node; `u_c = M_c` on the main sphere, `c₂` on the ghost.
  The ghost cross-ratio is `κ`;
* `P1ClsC01NF α m a₂ c`: `α` is isomorphic to `(p1CDom01F τ_m a₂, u_c)`, the domain of the corner
  chart `τ_m = p1cdTau m` over `a₁ = 0 ≠ a₂` (`0 < |a₂| < 1/2`);
* `P1ClsCNF α m c`: `α` is isomorphic to `(chain3Dom τ_m, M_c ∘ c.fold)`, the corner domain over
  `a₁ = a₂ = 0`: the chain of a main sphere and two ghosts, the label `m` on the middle ghost;
* `P1ClsC0NF α m a₂ c`: the corner normal form over `a₁ = 0` (`a₂ = 0`: chain; `a₂ ≠ 0`: type `01`);
* `P1ClsDNF α`: `T` normal form or chain normal form.

## Main results

* `p1cls_TNF_val`, `p1cls_C01NF_val`, `p1cls_CNF_val`, `p1cls_DNF_diag`: the three marked values
  of each normal form are `c₂`;
* **`p1clsTDomIso`**: for a holomorphic automorphism `Φ` of `S²` fixing `e₂`, `Φ` on the main
  sphere and the scaling `w ↦ (λ'/λ) w` on the ghost form an isomorphism
  `p1TripDom0F λ κ ≅ p1TripDom0F λ' κ`;
* **`p1cls_iso_T`**: two `T` normal forms with the same `κ` and the same value `c₂ = c'₂` are
  isomorphic (any `λ, λ'`);
* **`p1cls_C01_T1`**, `p1cls_C01_T0`, `p1cls_C01_T2`, **`p1cls_C01_T`**: a corner normal form of
  type `01` with label `τ_m` is a `T` normal form with `κ = κ_m(c(a₂))` (`p1clsKap`: `κ₀`, `κ_s`,
  `κ₂` for `m = 0, 1, 2`), through `p1cmIso01F`, `p1cmIso01F_τ0`, `p1cmIso01F_τ2`;
* **`p1clsChainIso`**, **`p1cls_iso_C`**: `Φ ⊔ id ⊔ id` is an automorphism of the chain, and two
  chain normal forms with the same label and value are isomorphic;
* witnesses: `p1cls_TNF_centre` (`p1TripCentreF`), `p1cls_CNF_centre` (`p1CCentreF`),
  `p1cls_C01NF_obj` (an object on `p1CDom01F τ_m a₂` with the map `u_c`), `p1cls_DNF_centre`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Metric Filter

noncomputable section

namespace GWMemoir

variable {k : ℕ} {δ : ℝ}

/-! ## 1. The normal form at `D₁₂₃` over `a = 0` -/

section T

/-- **The normal form at `D₁₂₃`**: an isomorphism of the domain of `α` onto `p1TripDom0F λ κ`
along which the map of `α` is `u_c` (`M_c` on the main sphere, `c₂` on the ghost). -/
def P1ClsTNF (α : StableMap omS2 3 k δ) (l κ : ℂ) (h : P1TripLam l κ) (c : p1Conf3) : Prop :=
  ∃ f : α.dom.Iso (p1TripDom0F l κ h), ∀ x, p1NCentreU c (f.φ x) = α.u x

/-- The marked points of `p1TripDom0F` lie on the ghost. -/
lemma p1cls_TDom_marked {l κ : ℂ} (h : P1TripLam l κ) (i : Fin 3) :
    ∃ y, (p1TripDom0F l κ h).marked i = (Sum.inr y : S22) :=
  ⟨_, (p1TripDom0F_marked h i).trans (p1TripMarked_lab i)⟩

/-- **The marked values of the normal form at `D₁₂₃`** are all `c₂`. -/
theorem p1cls_TNF_val {α : StableMap omS2 3 k δ} {l κ : ℂ} {h : P1TripLam l κ} {c : p1Conf3}
    (hα : P1ClsTNF α l κ h c) (i : Fin 3) : α.u (α.dom.marked i) = p1Pt c 2 := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨y, hy⟩ := p1cls_TDom_marked h i
  rw [← hf, f.marked, hy, p1NCentreU_inr]

theorem p1cls_TNF_ev {α : StableMap omS2 3 k δ} {l κ : ℂ} {h : P1TripLam l κ} {c : p1Conf3}
    (hα : P1ClsTNF α l κ h c) : p1cmObjEv α = (p1Pt c 2, p1Pt c 2, p1Pt c 2) :=
  Prod.ext (p1cls_TNF_val hα 0) (Prod.ext (p1cls_TNF_val hα 1) (p1cls_TNF_val hα 2))

/-- The scaling `z ↦ μ z` fixes `e₂`. -/
lemma p1cls_scale_pt2 {μ : ℂ} (hμ : μ ≠ 0) : sdlJ_scale μ hμ (pt 2) = pt 2 := by
  rw [← nodeSa_chi_symm_zero, sdlJ_scale_chi, mul_zero]

lemma p1cls_holo_aut (Φ : HolAutS2) (x : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MAutDiffeo Φ) x).comp (jStdMap x) =
      (jStdMap (p1MAutDiffeo Φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1MAutDiffeo Φ) x) :=
  ContinuousLinearMap.ext fun v => (Φ.holo x v).symm

/-- **The isomorphisms of the domains at `D₁₂₃` with one `κ`**: for a holomorphic automorphism
`Φ` of `S²` fixing `e₂`, `Φ` on the main sphere and the scaling `w ↦ (λ'/λ) w` on the ghost form
an isomorphism `p1TripDom0F λ κ ≅ p1TripDom0F λ' κ`. -/
def p1clsTDomIso {l l' κ : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ) (Φ : HolAutS2)
    (hΦ : Φ.φ (pt 2) = pt 2) : (p1TripDom0F l κ h).Iso (p1TripDom0F l' κ h') where
  φ := Diffeomorph.sumCongr (p1MAutDiffeo Φ)
    (sdlJ_scale (l' / l) (div_ne_zero (p1tco_lam_ne_zero h') (p1tco_lam_ne_zero h)))
  holo := by
    rintro (x | x)
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo Φ)
          (sdlJ_scale (l' / l) _)) (Sum.inl x)).comp (jStdMap x) =
        (jStdMap (p1MAutDiffeo Φ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr
          (p1MAutDiffeo Φ) (sdlJ_scale (l' / l) _)) (Sum.inl x))
      rw [nodeProp24_mfderiv_sum_inl]; exact p1cls_holo_aut Φ x
    · change (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (Diffeomorph.sumCongr (p1MAutDiffeo Φ)
          (sdlJ_scale (l' / l) _)) (Sum.inr x)).comp (jStdMap x) =
        (jStdMap (sdlJ_scale (l' / l) _ x)).comp (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2)
          (Diffeomorph.sumCongr (p1MAutDiffeo Φ) (sdlJ_scale (l' / l) _)) (Sum.inr x))
      rw [nodeProp24_mfderiv_sum_inr]; exact sdlJ_scale_holo _ x
  marked i := by
    have hl := p1tco_lam_ne_zero h
    change Diffeomorph.sumCongr (p1MAutDiffeo Φ) (sdlJ_scale (l' / l) _)
      (p1TripMarked l κ (p1TripLab i)) = p1TripMarked l' κ (p1TripLab i)
    rw [p1TripMarked_lab, p1TripMarked_lab]
    fin_cases i
    · change Sum.inr (sdlJ_scale (l' / l) _ (nodeU_chart.symm l)) = Sum.inr (nodeU_chart.symm l')
      rw [sdlJ_scale_chi, div_mul_cancel₀ _ hl]
    · change Sum.inr (sdlJ_scale (l' / l) _ (-pt 2)) = Sum.inr (-pt 2)
      rw [p1td_scale_neg]
    · change Sum.inr (sdlJ_scale (l' / l) _ (nodeU_chart.symm (l * κ))) =
        Sum.inr (nodeU_chart.symm (l' * κ))
      rw [sdlJ_scale_chi, ← mul_assoc, div_mul_cancel₀ _ hl]
  nodes := by
    change Sym2.map (Diffeomorph.sumCongr (p1MAutDiffeo Φ) (sdlJ_scale (l' / l) _)) ''
      {s(Sum.inl (pt 2), Sum.inr (pt 2))} = {s(Sum.inl (pt 2), Sum.inr (pt 2))}
    rw [image_singleton, Sym2.map_mk]
    change {s(Sum.inl (Φ.φ (pt 2)), Sum.inr (sdlJ_scale (l' / l) _ (pt 2)))} = _
    rw [hΦ, p1cls_scale_pt2]

lemma p1clsTDomIso_inl {l l' κ : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ) (Φ : HolAutS2)
    (hΦ : Φ.φ (pt 2) = pt 2) (x : S2) :
    (p1clsTDomIso h h' Φ hΦ).φ (Sum.inl x) = Sum.inl (Φ.φ x) := rfl

lemma p1clsTDomIso_inr {l l' κ : ℂ} (h : P1TripLam l κ) (h' : P1TripLam l' κ) (Φ : HolAutS2)
    (hΦ : Φ.φ (pt 2) = pt 2) (x : S2) : ∃ y, (p1clsTDomIso h h' Φ hΦ).φ (Sum.inr x) = Sum.inr y :=
  ⟨_, rfl⟩

/-- `M_{c'}⁻¹ ∘ M_c` fixes `e₂` when `c₂ = c'₂`. -/
lemma p1cls_mob_fix2 {c c' : p1Conf3} (h2 : p1Pt c 2 = p1Pt c' 2) :
    (p1MAutComp (p1MobAut c) (p1MobAut c').symm).φ (pt 2) = pt 2 := by
  change p1MobInv c' (p1Mob c (pt 2)) = pt 2
  rw [p1Mob_eval, h2, p1MobInv_eval]

/-- **`u_{c'} ∘ (M_{c'}⁻¹ M_c ⊔ ψ) = u_c`** for `c₂ = c'₂` and any map `ψ` of the ghost. -/
lemma p1cls_centreU_comp {c c' : p1Conf3} (h2 : p1Pt c 2 = p1Pt c' 2) {g : S22 → S22}
    (hl : ∀ x, g (Sum.inl x) = Sum.inl ((p1MAutComp (p1MobAut c) (p1MobAut c').symm).φ x))
    (hr : ∀ x, ∃ y, g (Sum.inr x) = Sum.inr y) (y : S22) :
    p1NCentreU c' (g y) = p1NCentreU c y := by
  rcases y with x | x
  · rw [hl, p1NCentreU_inl, p1NCentreU_inl]
    change p1Mob c' (p1MobInv c' (p1Mob c x)) = p1Mob c x
    rw [p1Mob_p1MobInv]
  · obtain ⟨y, hy⟩ := hr x
    rw [hy, p1NCentreU_inr, p1NCentreU_inr, h2]

/-- **Two normal forms at `D₁₂₃` with the same `κ` and the same value are isomorphic**, for any
scales `λ, λ'`: `M_{c'}⁻¹ ∘ M_c` on the main sphere and `w ↦ (λ'/λ) w` on the ghost. -/
theorem p1cls_iso_T {α β : StableMap omS2 3 k δ} {l l' κ : ℂ} {h : P1TripLam l κ}
    {h' : P1TripLam l' κ} {c c' : p1Conf3} (hα : P1ClsTNF α l κ h c) (hβ : P1ClsTNF β l' κ h' c')
    (h2 : p1Pt c 2 = p1Pt c' 2) : Nonempty (α.Iso β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  set D := p1clsTDomIso h h' _ (p1cls_mob_fix2 h2)
  refine ⟨⟨f.trans (D.trans g.symm), fun x => ?_⟩⟩
  rw [NodalSurface.Iso.trans_apply, NodalSurface.Iso.trans_apply, ← hg,
    NodalSurface.Iso.apply_symm_apply, ← hf]
  exact p1cls_centreU_comp h2 (fun x => rfl) (p1clsTDomIso_inr h h' _ _) _

/-- **The centre at `D₁₂₃` is in normal form** (`p1TripCentreF`). -/
theorem p1cls_TNF_centre {l κ : ℂ} (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ}
    (hd : d < 2 * Real.pi) : P1ClsTNF (p1TripCentreF h c hd) l κ h c :=
  ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩

end T

/-! ## 2. The corner normal form of type `01` is a normal form at `D₁₂₃` -/

section C01

/-- **The corner normal form of type `01`** (`a₁ = 0 ≠ a₂`) with the label `τ_m`: an isomorphism of
the domain of `α` onto `p1CDom01F τ_m a₂` along which the map of `α` is `u_c`. -/
def P1ClsC01NF (α : StableMap omS2 3 k δ) (m : Fin 3) (a₂ : ℂ) (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2)
    (c : p1Conf3) : Prop :=
  ∃ f : α.dom.Iso (p1CDom01F (p1cdTau m) a₂ h0 ha), ∀ x, p1NCentreU c (f.φ x) = α.u x

/-- **The ghost coordinate of the corner `τ_m` over `a₁ = 0`**: `κ₀(c(a₂))`, `κ_s(c(a₂))`,
`κ₂(c(a₂))` for `m = 0, 1, 2`. -/
def p1clsKap : Fin 3 → ℂ → ℂ
  | 0, a => p1cmKap0A a
  | 1, a => p1cmKapA a
  | 2, a => p1cmKap2A a

/-- A normal form of type `01` composed with an isomorphism onto a domain at `D₁₂₃` which is the
identity on the main sphere and keeps the ghost. -/
lemma p1cls_C01_T_of {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {h0 : a₂ ≠ 0}
    {ha : ‖a₂‖ < 1 / 2} {c : p1Conf3} {l κ : ℂ} {hl : P1TripLam l κ}
    (g : (p1CDom01F (p1cdTau m) a₂ h0 ha).Iso (p1TripDom0F l κ hl))
    (gl : ∀ x, g.φ (Sum.inl x) = Sum.inl x) (gr : ∀ x, ∃ y, g.φ (Sum.inr x) = Sum.inr y)
    (hα : P1ClsC01NF α m a₂ h0 ha c) : P1ClsTNF α l κ hl c := by
  obtain ⟨f, hf⟩ := hα
  refine ⟨f.trans g, fun x => ?_⟩
  rw [NodalSurface.Iso.trans_apply, ← hf]
  generalize f.φ x = y
  rcases y with z | z
  · rw [gl]
  · obtain ⟨w, hw⟩ := gr z
    rw [hw, p1NCentreU_inr, p1NCentreU_inr]

/-- **Type `01`, label `τ₁`**: the normal form is the normal form at `D₁₂₃` with
`κ = κ_s(c(a₂))`. -/
theorem p1cls_C01_T1 {α : StableMap omS2 3 k δ} {a₂ : ℂ} {h0 : a₂ ≠ 0} {ha : ‖a₂‖ < 1 / 2}
    {c : p1Conf3} {l : ℂ} (hl : P1TripLam l (p1cmKapA a₂)) (hα : P1ClsC01NF α 1 a₂ h0 ha c) :
    P1ClsTNF α l (p1cmKapA a₂) hl c :=
  p1cls_C01_T_of (p1cmIso01F h0 ha hl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) hα

/-- **Type `01`, label `τ₀`**: the normal form at `D₁₂₃` with `κ = κ₀(c(a₂))`. -/
theorem p1cls_C01_T0 {α : StableMap omS2 3 k δ} {a₂ : ℂ} {h0 : a₂ ≠ 0} {ha : ‖a₂‖ < 1 / 2}
    {c : p1Conf3} {l : ℂ} (hl : P1TripLam l (p1cmKap0A a₂)) (hα : P1ClsC01NF α 0 a₂ h0 ha c) :
    P1ClsTNF α l (p1cmKap0A a₂) hl c :=
  p1cls_C01_T_of (p1cmIso01F_τ0 h0 ha hl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) hα

/-- **Type `01`, label `τ₂`**: the normal form at `D₁₂₃` with `κ = κ₂(c(a₂))`. -/
theorem p1cls_C01_T2 {α : StableMap omS2 3 k δ} {a₂ : ℂ} {h0 : a₂ ≠ 0} {ha : ‖a₂‖ < 1 / 2}
    {c : p1Conf3} {l : ℂ} (hl : P1TripLam l (p1cmKap2A a₂)) (hα : P1ClsC01NF α 2 a₂ h0 ha c) :
    P1ClsTNF α l (p1cmKap2A a₂) hl c :=
  p1cls_C01_T_of (p1cmIso01F_τ2 h0 ha hl) (fun _ => rfl) (fun _ => ⟨_, rfl⟩) hα

/-- **A corner normal form of type `01` is a normal form at `D₁₂₃`** with `κ = κ_m(c(a₂))`, in
every chart `λ` with `κ ∈ Λ_λ`. -/
theorem p1cls_C01_T {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {h0 : a₂ ≠ 0}
    {ha : ‖a₂‖ < 1 / 2} {c : p1Conf3} {l : ℂ} (hl : P1TripLam l (p1clsKap m a₂))
    (hα : P1ClsC01NF α m a₂ h0 ha c) : P1ClsTNF α l (p1clsKap m a₂) hl c := by
  fin_cases m
  · exact p1cls_C01_T0 hl hα
  · exact p1cls_C01_T1 hl hα
  · exact p1cls_C01_T2 hl hα

/-- `κ_m(c(a₂)) ∈ Λ_λ` for some `λ` (`λ = 1` for `m = 0, 1`, `λ = 1/κ₂` for `m = 2`). -/
theorem p1cls_kap_lam (m : Fin 3) {a₂ : ℂ} (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) :
    ∃ l, P1TripLam l (p1clsKap m a₂) := by
  have hc0 := nodeSa_c_ne_zero a₂
  have hc := p1cm_c_lt h0 ha
  fin_cases m
  · exact ⟨1, p1cm0_lam_one hc0 hc⟩
  · exact ⟨1, p1cm_lam_one hc0 hc⟩
  · exact ⟨_, p1cm2_lam_inv hc0 hc⟩

/-- **The marked values of the corner normal form of type `01`** are all `c₂`. -/
theorem p1cls_C01NF_val {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {h0 : a₂ ≠ 0}
    {ha : ‖a₂‖ < 1 / 2} {c : p1Conf3} (hα : P1ClsC01NF α m a₂ h0 ha c) (i : Fin 3) :
    α.u (α.dom.marked i) = p1Pt c 2 := by
  obtain ⟨l, hl⟩ := p1cls_kap_lam m h0 ha
  exact p1cls_TNF_val (p1cls_C01_T hl hα) i

/-- The stability of the object of type `01` with the map `u_c` after forgetting `σ₁, σ₂`. -/
lemma p1cls_C01obj_forget (τ : Equiv.Perm (Fin 3)) {a₂ : ℂ} (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2)
    (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) (x : S22)
    (hx : ((p1NObjM d (p1NCentreU c) (p1cdZ01 (nodeSa_c a₂)) (p1cdAdm01 (p1cdPar_c h0 ha))
      (p1NReg0_centre c hd) (p1NArea0_centre c)).dom.forgetMarked (p1cdLab τ)).IsUnstableComponent
        x) :
    0 < (p1NObjM d (p1NCentreU c) (p1cdZ01 (nodeSa_c a₂)) (p1cdAdm01 (p1cdPar_c h0 ha))
      (p1NReg0_centre c hd) (p1NArea0_centre c)).dom.area omS2
        (p1NObjM d (p1NCentreU c) (p1cdZ01 (nodeSa_c a₂)) (p1cdAdm01 (p1cdPar_c h0 ha))
          (p1NReg0_centre c hd) (p1NArea0_centre c)).u x := by
  rcases x with y | y
  · exact p1NCentre_area_pos c y
  · exact absurd hx (p1co01F_ghost τ (p1cdPar_c h0 ha) y)

/-- **The object of type `01` with the map `u_c`**: `(p1CDom01F τ a₂, u_c)`, `d < 2π`. -/
def p1clsC01Obj (τ : Equiv.Perm (Fin 3)) {a₂ : ℂ} (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2)
    (c : p1Conf3) (d : ℝ) (hd : d < 2 * Real.pi) : StableMap omS2 3 3 d :=
  (p1NObjM d (p1NCentreU c) (p1cdZ01 (nodeSa_c a₂)) (p1cdAdm01 (p1cdPar_c h0 ha))
    (p1NReg0_centre c hd) (p1NArea0_centre c)).forgetMarked (p1cdLab τ)
    (p1cls_C01obj_forget τ h0 ha c d hd)

/-- **Witness**: the object of type `01` with the map `u_c` is in the corner normal form. -/
theorem p1cls_C01NF_obj (m : Fin 3) {a₂ : ℂ} (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2) (c : p1Conf3)
    {d : ℝ} (hd : d < 2 * Real.pi) :
    P1ClsC01NF (p1clsC01Obj (p1cdTau m) h0 ha c d hd) m a₂ h0 ha c :=
  ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩

end C01

/-! ## 3. The chain normal form over `a₁ = a₂ = 0` -/

section Chain

/-- **The chain normal form** with the label `τ_m`: an isomorphism of the domain of `α` onto
`chain3Dom τ_m` along which the map of `α` is `M_c ∘ c.fold` (`M_c` on the main sphere, `c₂` on the
two ghosts). -/
def P1ClsCNF (α : StableMap omS2 3 k δ) (m : Fin 3) (c : p1Conf3) : Prop :=
  ∃ f : α.dom.Iso (chain3Dom (p1cdTau m)), ∀ x, p1Mob c (ntCentre3.fold (f.φ x)) = α.u x

lemma p1cls_notMem_main {v : Fin (chain3.k + 1)} (hv : v ≠ 0) : v ∉ ntCentre3.main := by
  rw [ntCentre3_main]
  exact fun h => hv (Finset.mem_singleton.1 h)

/-- The marked points of the chain lie on the ghosts. -/
lemma p1cls_chain_marked (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    ∃ (v : Fin (chain3.k + 1)) (z : S2), v ≠ 0 ∧
      (chain3Dom τ).marked i = NTSph.comp chain3.k v z := by
  refine ⟨chain3V (chain3Lab (τ i)), pt (chain3Z (chain3Lab (τ i))), ?_, rfl⟩
  generalize τ i = j
  fin_cases j
  · exact (by decide : (2 : Fin 3) ≠ 0)
  · exact (by decide : (2 : Fin 3) ≠ 0)
  · exact (by decide : (1 : Fin 3) ≠ 0)

/-- **The marked values of the chain normal form** are all `c₂`. -/
theorem p1cls_CNF_val {α : StableMap omS2 3 k δ} {m : Fin 3} {c : p1Conf3}
    (hα : P1ClsCNF α m c) (i : Fin 3) : α.u (α.dom.marked i) = p1Pt c 2 := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨v, z, hv, hz⟩ := p1cls_chain_marked (p1cdTau m) i
  rw [← hf, f.marked, hz, ntCentre3.fold_ghost (p1cls_notMem_main hv), p1Mob_eval]

/-- `mfderiv` of a component inclusion of the chain is the identity. -/
lemma p1cls_mfderiv_comp (v : Fin (chain3.k + 1)) (z : S2) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp chain3.k v) z : E2 →L[ℝ] E2) =
      ContinuousLinearMap.id ℝ E2 := by
  have e := NTSph.mfderiv_comp_eq (I' := 𝓘(ℝ, E2)) chain3.k v
    (id : NTSph chain3.k → NTSph chain3.k) z
  rw [mfderiv_id] at e
  exact e.symm

/-- **The diffeomorphism `Φ ⊔ id ⊔ id` of the chain.** -/
def p1clsChainD (Φ : HolAutS2) : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) chain3.X.S chain3.X.S ∞ :=
  Diffeomorph.sumCongr (p1MAutDiffeo Φ) (Diffeomorph.refl 𝓘(ℝ, E2) (NTSph 1) ∞)

/-- `Φ ⊔ id ⊔ id` reads on each component as `Φ` or the identity. -/
lemma p1clsChainD_comp (Φ : HolAutS2) (v : Fin (chain3.k + 1)) (z : S2) :
    p1clsChainD Φ (NTSph.comp chain3.k v z) =
      NTSph.comp chain3.k v (if v = 0 then Φ.φ z else z) := by
  induction v using Fin.cases with
  | zero => rfl
  | succ v => rw [if_neg (Fin.succ_ne_zero v)]; rfl

lemma p1clsChainD_holo (Φ : HolAutS2) (x : chain3.X.S) :
    (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1clsChainD Φ) x).comp (chain3.X.j.J x) =
      (chain3.X.j.J (p1clsChainD Φ x)).comp
        (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1clsChainD Φ) x) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  set g : S2 → S2 := fun z => if v = 0 then Φ.φ z else z with hg
  have hcomp : (p1clsChainD Φ : chain3.X.S → chain3.X.S) ∘ NTSph.comp chain3.k v =
      NTSph.comp chain3.k v ∘ g :=
    funext fun z => p1clsChainD_comp Φ v z
  have hgd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) g z := by
    by_cases hv : v = 0
    · simp only [hg, hv, if_true]
      exact (Φ.smooth_φ z).mdifferentiableAt (by simp)
    · simp only [hg, hv, if_false]
      exact mdifferentiableAt_id
  have hcd : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (NTSph.comp chain3.k v) (g z) :=
    (NTSph.contMDiff_comp chain3.k v (g z)).mdifferentiableAt (by simp)
  have hD : (mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (p1clsChainD Φ) (NTSph.comp chain3.k v z) :
      E2 →L[ℝ] E2) = mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) g z := by
    rw [NTSph.mfderiv_comp_eq, hcomp, mfderiv_comp z hcd hgd, p1cls_mfderiv_comp]
    rfl
  have hJ : ∀ w : S2, chain3.X.j.J (NTSph.comp chain3.k v w) = jStdMap w := fun w =>
    NTSph.ntJ_comp chain3.k v w
  rw [hD, p1clsChainD_comp, hJ, hJ]
  by_cases hv : v = 0
  · have e : g = Φ.φ := funext fun z => by simp [hg, hv]
    rw [e, if_pos hv]
    exact ContinuousLinearMap.ext fun w => (Φ.holo z w).symm
  · have e : g = id := funext fun z => by simp [hg, hv]
    rw [e, if_neg hv, mfderiv_id]
    rfl

/-- `Φ ⊔ id ⊔ id` keeps the nodes when `Φ` fixes `e₂`. -/
lemma p1clsChainD_nodes (Φ : HolAutS2) (hΦ : Φ.φ (pt 2) = pt 2) :
    ∀ p ∈ chain3.X.nodes, Sym2.map (p1clsChainD Φ) p = p := by
  intro p hp
  rw [chain3_nodes] at hp
  rcases hp with rfl | rfl
  · change s(p1clsChainD Φ (NTSph.comp chain3.k 0 (pt 2)),
        p1clsChainD Φ (NTSph.comp chain3.k 1 (pt 2))) =
      s(NTSph.comp chain3.k 0 (pt 2), NTSph.comp chain3.k 1 (pt 2))
    rw [p1clsChainD_comp, p1clsChainD_comp, if_pos rfl, if_neg (by decide), hΦ]
  · change s(p1clsChainD Φ (NTSph.comp chain3.k 1 (-pt 2)),
        p1clsChainD Φ (NTSph.comp chain3.k 2 (pt 2))) =
      s(NTSph.comp chain3.k 1 (-pt 2), NTSph.comp chain3.k 2 (pt 2))
    rw [p1clsChainD_comp, p1clsChainD_comp, if_neg (by decide), if_neg (by decide)]

/-- **The automorphism `Φ ⊔ id ⊔ id` of the chain** for a holomorphic automorphism `Φ` of `S²`
fixing `e₂` (the node of the main sphere): the marked points lie on the ghosts. -/
def p1clsChainIso (τ : Equiv.Perm (Fin 3)) (Φ : HolAutS2) (hΦ : Φ.φ (pt 2) = pt 2) :
    (chain3Dom τ).Iso (chain3Dom τ) where
  φ := p1clsChainD Φ
  holo x := p1clsChainD_holo Φ x
  marked i := by
    obtain ⟨v, z, hv, hz⟩ := p1cls_chain_marked τ i
    rw [hz]
    exact (p1clsChainD_comp Φ v z).trans (by rw [if_neg hv])
  nodes := by
    change Sym2.map (p1clsChainD Φ) '' chain3.X.nodes = chain3.X.nodes
    rw [Set.image_congr (p1clsChainD_nodes Φ hΦ), Set.image_id']

lemma p1clsChainIso_apply (τ : Equiv.Perm (Fin 3)) (Φ : HolAutS2) (hΦ : Φ.φ (pt 2) = pt 2)
    (x : chain3.X.S) : (p1clsChainIso τ Φ hΦ).φ x = p1clsChainD Φ x := rfl

/-- **`M_{c'} ∘ c.fold ∘ (M_{c'}⁻¹ M_c ⊔ id ⊔ id) = M_c ∘ c.fold`** for `c₂ = c'₂`. -/
lemma p1cls_chain_comp {c c' : p1Conf3} (h2 : p1Pt c 2 = p1Pt c' 2) (x : chain3.X.S) :
    p1Mob c' (ntCentre3.fold (p1clsChainD (p1MAutComp (p1MobAut c) (p1MobAut c').symm) x)) =
      p1Mob c (ntCentre3.fold x) := by
  obtain ⟨v, z, rfl⟩ := NTSph.exists_comp (k := chain3.k) x
  rw [p1clsChainD_comp]
  by_cases hv : v = 0
  · subst hv
    have hu : ∀ w, ntCentre3.u 0 w = w := fun w =>
      congrFun (NTCentre.std_u_main (Finset.mem_singleton_self 0)) w
    rw [if_pos rfl, ntCentre3.fold_comp_apply, ntCentre3.fold_comp_apply, hu, hu]
    change p1Mob c' (p1MobInv c' (p1Mob c z)) = p1Mob c z
    rw [p1Mob_p1MobInv]
  · rw [if_neg hv, ntCentre3.fold_ghost (p1cls_notMem_main hv), p1Mob_eval, p1Mob_eval, h2]

/-- **Two chain normal forms with the same label and the same value are isomorphic**, through
`M_{c'}⁻¹ M_c ⊔ id ⊔ id`. -/
theorem p1cls_iso_C {α β : StableMap omS2 3 k δ} {m : Fin 3} {c c' : p1Conf3}
    (hα : P1ClsCNF α m c) (hβ : P1ClsCNF β m c') (h2 : p1Pt c 2 = p1Pt c' 2) :
    Nonempty (α.Iso β) := by
  obtain ⟨f, hf⟩ := hα
  obtain ⟨g, hg⟩ := hβ
  set D := p1clsChainIso (p1cdTau m) _ (p1cls_mob_fix2 h2)
  refine ⟨⟨f.trans (D.trans g.symm), fun x => ?_⟩⟩
  rw [NodalSurface.Iso.trans_apply, NodalSurface.Iso.trans_apply, ← hg,
    NodalSurface.Iso.apply_symm_apply, ← hf]
  exact p1cls_chain_comp h2 _

/-- **Witness**: the forgetful centre `p1CCentreF τ_m C c` of a corner chart is in the chain
normal form. -/
theorem p1cls_CNF_centre (m : Fin 3) (C : NTChart chain3 ntCentre3) (c : p1Conf3) :
    P1ClsCNF (p1CCentreF (p1cdTau m) C c) m c :=
  ⟨NodalSurface.Iso.refl _, fun _ => rfl⟩

end Chain

/-! ## 4. The normal forms over the small diagonal -/

section Diag

/-- **The corner normal form over `a₁ = 0`**: the chain for `a₂ = 0`, type `01` for `a₂ ≠ 0`. -/
def P1ClsC0NF (α : StableMap omS2 3 k δ) (m : Fin 3) (a₂ : ℂ) (c : p1Conf3) : Prop :=
  (a₂ = 0 ∧ P1ClsCNF α m c) ∨ ∃ (h0 : a₂ ≠ 0) (ha : ‖a₂‖ < 1 / 2), P1ClsC01NF α m a₂ h0 ha c

/-- **The normal forms over the small diagonal**: at `D₁₂₃` over `a = 0`, or a chain. -/
def P1ClsDNF (α : StableMap omS2 3 k δ) : Prop :=
  (∃ l κ h c, P1ClsTNF α l κ h c) ∨ ∃ m c, P1ClsCNF α m c

theorem p1cls_C0NF_val {α : StableMap omS2 3 k δ} {m : Fin 3} {a₂ : ℂ} {c : p1Conf3}
    (hα : P1ClsC0NF α m a₂ c) (i : Fin 3) : α.u (α.dom.marked i) = p1Pt c 2 := by
  rcases hα with ⟨-, h⟩ | ⟨h0, ha, h⟩
  · exact p1cls_CNF_val h i
  · exact p1cls_C01NF_val h i

/-- **The marked values of the normal forms over the small diagonal are equal.** -/
theorem p1cls_DNF_diag {α : StableMap omS2 3 k δ} (hα : P1ClsDNF α) : P1cmDiag (p1cmObjEv α) := by
  have key : ∀ q : S2, (∀ i, α.u (α.dom.marked i) = q) → P1cmDiag (p1cmObjEv α) :=
    fun q hq => ⟨(hq 1).trans (hq 0).symm, (hq 2).trans (hq 0).symm⟩
  rcases hα with ⟨l, κ, h, c, hc⟩ | ⟨m, c, hc⟩
  · exact key _ (p1cls_TNF_val hc)
  · exact key _ (p1cls_CNF_val hc)

/-- **Normal forms over the small diagonal are not normal forms off it.** -/
theorem p1cls_DNF_not_NF {α : StableMap omS2 3 k δ} (hα : P1ClsDNF α) : ¬ P1ClsNF α :=
  fun h => p1cls_nf_not_diag h (p1cls_DNF_diag hα)

/-- Normal forms over the small diagonal are carried by isomorphisms. -/
theorem P1ClsDNF.of_iso {α β : StableMap omS2 3 k δ} (f : α.Iso β) (h : P1ClsDNF β) :
    P1ClsDNF α := by
  rcases h with ⟨l, κ, hl, c, g, hg⟩ | ⟨m, c, g, hg⟩
  · exact Or.inl ⟨l, κ, hl, c, f.φ.trans g, fun x => (hg _).trans (f.comm x)⟩
  · exact Or.inr ⟨m, c, f.φ.trans g, fun x => (hg _).trans (f.comm x)⟩

/-- **Witnesses**: the centres at `D₁₂₃` and the centres of the corner charts are in normal form
over the small diagonal, and the objects of type `01` with the map `u_c` are in the corner normal
form over `a₁ = 0`. -/
theorem p1cls_DNF_centre {l κ : ℂ} (h : P1TripLam l κ) (c : p1Conf3) {d : ℝ}
    (hd : d < 2 * Real.pi) (m : Fin 3) (C : NTChart chain3 ntCentre3) {a₂ : ℂ} (h0 : a₂ ≠ 0)
    (ha : ‖a₂‖ < 1 / 2) :
    P1ClsDNF (p1TripCentreF h c hd) ∧ P1ClsDNF (p1CCentreF (p1cdTau m) C c) ∧
      P1ClsC0NF (p1CCentreF (p1cdTau m) C c) m 0 c ∧
      P1ClsC0NF (p1clsC01Obj (p1cdTau m) h0 ha c d hd) m a₂ c :=
  ⟨Or.inl ⟨l, κ, h, c, p1cls_TNF_centre h c hd⟩, Or.inr ⟨m, c, p1cls_CNF_centre m C c⟩,
    Or.inl ⟨rfl, p1cls_CNF_centre m C c⟩, Or.inr ⟨h0, ha, p1cls_C01NF_obj m h0 ha c hd⟩⟩

end Diag

end GWMemoir
