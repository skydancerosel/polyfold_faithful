import SFT.Orbit.CauchyRiemannGluedLin
import SFT.Orbit.CauchyRiemannOrbit
import GWMemoir.GwIsoQOutRep

/-!
# The glued Cauchy–Riemann operator at a periodic orbit

Fish–Hofer, Notes II, 3.8, Lemma 3.3 and formula (3.55); blueprint 15.4 (1)–(3).  Let `J : ℝ^ι → End(ℝ × ℝ^ι)` be smooth, `γ` a smooth
`1`-periodic loop and `k` the covering number, with `(T, 0) + J(γ) (0, kγ') = 0`, and

  `q^x(s, t) = (Ts + c^x, γ(kt + m^x))`,   `q^y(s', t') = (Ts' + c^y, γ(kt' + m^y))`.

* `exists_rep_glueZ`: `⊕_a(h)` has a continuous representative which is `1`-periodic in `t`.
* `matching_orbitData`: the data match if `m^y = m^x + kϑ` in `ℝ/ℤ`.
* **`crGlueOrbit`**: the map `𝐋(a, (c^x, m^x), (c^y, m^y), h)`; **`isScSmooth_crGlueOrbit`**: it is sc-smooth on `|a| < 1/4`; the
  parameters `c`, `m` and `a` are independent variables here.
* **`glueZ_crGlueOrbit`**: formula (3.55) for `c^y = c^x + TR`, `m^y = m^x + kϑ` in `ℝ/ℤ`, in the coordinates `(s, t)` and `(s', t')`.
* **`IsReebOrbit.exists_glueZ_crGlueOrbit`**: the assumptions hold for the extension of `J̃` along every periodic orbit `([γ], T, k)`.
* An example: the unit circle in `ℝ²` with the covering number `2` and `a = 1/8`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped ContDiff Manifold
open Set Filter Topology MeasureTheory
open Polyfold Polyfold.CylinderSobolev GWMemoir GWMemoir.SobAlg GWMemoir.Neck

noncomputable section

namespace SFT.Orbit

variable {ι : Type} [Fintype ι]

/-- **`⊕_a(h)` has a continuous representative**, `1`-periodic in `t`. -/
theorem exists_rep_glueZ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β)
    (R ϑ : ℝ) {m : ℕ} (h : (pairSc ℓ δ h0 hmono (Option ι)) m) :
    ∃ G : ℝ × ℝ → Tgt ι, Continuous G ∧ (∀ s t, G (s, t + 1) = G (s, t)) ∧
      ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 R → (modZ ℓ δ h0 hmono R).vfn (glueZ ℓ δ h0 hmono hβ R ϑ m h) y = G y := by
  have hn : 2 ≤ ℓ + m := by omega
  have h1 : ∀ o, ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ (∀ s t, g (s, t + 1) = g (s, t)) ∧
      (H.val (plusRep hβ R ϑ (repP h o) (repN h o)) : ℝ × ℝ → ℝ) =ᵐ[cyl] g := fun o => by
    let u : H 2 (δ_nonneg δ h0 hmono m) := inclH (δ_nonneg δ h0 hmono m) (δ_nonneg δ h0 hmono m) hn le_rfl
      (plusRep hβ R ϑ (repP h o) (repN h o))
    exact ⟨gwIsoQ_repH u, gwIsoQ_repH_continuous u, gwIsoQ_repH_per u, gwIsoQ_repH_ae u⟩
  choose g hg hper he using h1
  refine ⟨fun y => vecE ι fun o => g o y, (vecE ι).continuous.comp (continuous_pi hg), fun s t => ?_, ?_⟩
  · simp only [hper]
  · filter_upwards [ae_all_iff.2 fun o => fn_glueZ_rep hβ R ϑ h o, ae_all_iff.2 he] with y e1 e2 hy
    exact congrArg (vecE ι) (funext fun o => (e1 o hy).trans (e2 o))

/-! ## 1. Matching data -/

section Match

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {J : P × (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} (hJ : ContDiff ℝ ∞ J) {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (k : ℕ)

/-- **The matching condition** `m^y = m^x + kϑ` in `ℝ/ℤ`. -/
theorem matching_orbitData {μx μy : P → ℝ} (hμx : ContDiff ℝ ∞ μx) (hμy : ContDiff ℝ ∞ μy) {p : P} {ϑ : ℝ}
    (h : ((μy p : ℝ) : AddCircle (1 : ℝ)) = ((μx p + k * ϑ : ℝ) : AddCircle (1 : ℝ))) :
    Matching (orbitData hJ hγ hper k hμx) (orbitData hJ hγ hper k hμy) p ϑ where
  J_eq _ := rfl
  q_eq t := by
    rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    have h1 : Function.Periodic γ 1 := hper
    have h2 := h1.int_mul n (k * t + μx p)
    rw [zsmul_eq_mul, mul_one] at hn
    rw [orbitData_q, orbitData_q, ← h2]
    congr 1; linarith

end Match

/-! ## 2. The operator -/

section Orbit

/-- The parameters `((c^x, m^x), (c^y, m^y))`. -/
abbrev GlPar : Type := (ℝ × ℝ) × (ℝ × ℝ)

variable {J : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι} (hJ : ContDiff ℝ ∞ J) {γ : ℝ → ι → ℝ} (hγ : ContDiff ℝ ∞ γ)
  (hper : ∀ t, γ (t + 1) = γ t) (k : ℕ)

/-- The data on `ℝ⁺ × S¹`, with the phase `m^x`. -/
def glDataX : CRData GlPar ι := orbitData (P := GlPar) (J := fun x => J x.2) (hJ.comp contDiff_snd) hγ hper k
  (μ := fun p => p.1.2) (contDiff_snd.comp contDiff_fst)

/-- The data on `ℝ⁻ × S¹`, with the phase `m^y`. -/
def glDataY : CRData GlPar ι := orbitData (P := GlPar) (J := fun x => J x.2) (hJ.comp contDiff_snd) hγ hper k
  (μ := fun p => p.2.2) (contDiff_snd.comp contDiff_snd)

variable (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- `H^{ℓ+m,δ_m}(ℝ⁺ × S¹, ℝ × ℝ^ι) ⊕ H^{ℓ+m,δ_m}(ℝ⁻ × S¹, ℝ × ℝ^ι)`. -/
abbrev glSc (ι : Type) [Fintype ι] (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) : ScBanach :=
  pairSc ℓ δ h0.le hmono (Option ι)

/-- **The map `𝐋(a, (c^x, m^x), (c^y, m^y), h) = 𝒟₀(𝒞(a, h))`**, on the level `m`. -/
def crGlueOrbit (a : ℂ) (m : ℕ) (x : GlPar × glSc ι 3 δ h0 hmono m) : glSc ι 2 δ h0 hmono m :=
  crGlue le_rfl δ h0.le hmono hβ (glDataX hJ hγ hper k) (glDataY hJ hγ hper k) a m x

/-- **`𝐋` is sc-smooth on `|a| < 1/4`**, `a = 0` included. -/
theorem isScSmooth_crGlueOrbit : IsScSmooth
    (E := (ScBanach.const ℂ).prod ((ScBanach.const GlPar).prod (glSc ι 3 δ h0 hmono))) (F := glSc ι 2 δ h0 hmono)
    {x | ‖x.1‖ < 1 / 4} fun x => crGlueOrbit hJ hγ hper k δ h0 hmono hβ x.1 0 x.2 :=
  isScSmooth_crGlue le_rfl hβ _ _

/-- **Formula (3.55)** at a periodic orbit.  Let `(T, 0) + J(γ) (0, kγ') = 0`, `0 < |a| < 1/4`, `R = φ(|a|)`, `a = |a| e^{-2πiϑ}`,
`c^y = c^x + TR` and `m^y = m^x + kϑ` in `ℝ/ℤ`.  Let `G` be a continuous representative of `⊕_a(h)`, `1`-periodic in `t`
(`exists_rep_glueZ`), and

  `w(s, t) = q^x(s, t) + G(s, t)`,   `w'(s', t') = q^y(s', t') + G(s' + R, t' + ϑ)`.

Then `w'(s', t') = w(s' + R, t' + ϑ)`, and `⊕̂_a(𝐋(a, (c^x, m^x), (c^y, m^y), h))` is `½ (∂_s w + J(w̄) ∂_t w)` almost everywhere on
`Z_a`, and `½ (∂_{s'} w' + J(w̄') ∂_{t'} w')` in the coordinates `s' = s - R`, `t' = t - ϑ`. -/
theorem glueZ_crGlueOrbit {T : ℝ} (hsol : ∀ u, ((T, 0) : Tgt ι) + J (γ u) (0, (k : ℝ) • deriv γ u) = 0) {a : ℂ} (ha : a ≠ 0)
    (ha' : ‖a‖ < 1 / 4) {cx mx cy my : ℝ} (hc : cy = cx + T * glLength a)
    (hm : ((my : ℝ) : AddCircle (1 : ℝ)) = ((mx + k * glTwist a : ℝ) : AddCircle (1 : ℝ))) {j : ℕ} (h : glSc ι 3 δ h0 hmono j)
    {G : ℝ × ℝ → Tgt ι} (hG : ContinuousOn G (Ioo 0 (glLength a) ×ˢ univ)) (hGper : ∀ s t, G (s, t + 1) = G (s, t))
    (hh : ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
      (modZ 3 δ h0.le hmono (glLength a)).vfn (glueZ 3 δ h0.le hmono hβ (glLength a) (glTwist a) j h) y = G y) :
    let w : ℝ × ℝ → Tgt ι := fun y => (T * y.1 + cx, γ (k * y.2 + mx)) + G y
    let w' : ℝ × ℝ → Tgt ι := fun y => (T * y.1 + cy, γ (k * y.2 + my)) + G (y + (glLength a, glTwist a))
    let L := (modZ 2 δ h0.le hmono (glLength a)).vfn (glueZ 2 δ h0.le hmono hβ (glLength a) (glTwist a) j
      (crGlueOrbit hJ hγ hper k δ h0 hmono hβ a j (((cx, mx), (cy, my)), h)))
    (∀ y, w' y = w (y + (glLength a, glTwist a))) ∧
    (∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) → DifferentiableAt ℝ w y ∧
      L y = (1 / 2 : ℝ) • (fderiv ℝ w y (1, 0) + J (w y).2 (fderiv ℝ w y (0, 1)))) ∧
    ∀ᵐ y ∂cyl, y.1 ∈ Ioo (-glLength a) 0 → DifferentiableAt ℝ w' y ∧
      L (Neck.shT (-glLength a) (-glTwist a) y) =
        (1 / 2 : ℝ) • (fderiv ℝ w' y (1, 0) + J (w' y).2 (fderiv ℝ w' y (0, 1))) := by
  subst hc
  have hma : Matching (glDataX hJ hγ hper k) (glDataY hJ hγ hper k) ((cx, mx), (cx + T * glLength a, my)) (glTwist a) :=
    matching_orbitData (P := GlPar) (hJ.comp contDiff_snd) hγ hper k (contDiff_snd.comp contDiff_fst)
      (contDiff_snd.comp contDiff_snd) hm
  have hq : (glDataX hJ hγ hper k).IsHol T ((cx, mx), (cx + T * glLength a, my)) :=
    isHol_orbitData (P := GlPar) (hJ.comp contDiff_snd) hγ hper k (contDiff_snd.comp contDiff_fst) hsol
  obtain ⟨h1, h2⟩ := glueZ_crGlue_neg le_rfl hβ ha ha' hma hq cx h hG hGper hh
  exact ⟨h1, glueZ_crGlue le_rfl hβ ha ha' hma hq cx h (hG.mono (Set.prod_mono subset_rfl (subset_univ _))) hh, h2⟩

end Orbit

/-! ## 3. Periodic orbits of the Reeb vector field -/

section Reeb

variable {E Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ} {H : StableHamiltonian E Q n}

/-- **Formula (3.55) for the periodic orbits of `(Q, λ, ω)`**: let `φ : Q → ℝ^ι` be a proper embedding.  There is a smooth extension
`J` of `J̃` such that for every periodic orbit `([γ], T, k)`, every `γ ∈ [γ]`, all matching data and every `h` the glued
section `⊕̂_a(𝐋(a, (c^x, m^x), (c^y, m^y), h))` is the Cauchy–Riemann expression of `q^x + ⊕_a(h)`, `q^x(s, t) = (Ts + c^x, φ(γ(kt + m^x)))`. -/
theorem _root_.SFT.IsReebOrbit.exists_glueZ_crGlueOrbit (J : H.CompatibleJ) {φ : Q → ι → ℝ} (hφ : IsProperEmbedding E φ)
    (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β) :
    ∃ (JV : (ι → ℝ) → Tgt ι →L[ℝ] Tgt ι) (hJ : ContDiff ℝ ∞ JV),
      (∀ (q : Q) (a : ℝ) (v : E), JV (φ q) (a, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) φ q v) =
        ((J.Jtilde q (a, v)).1, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) φ q (J.Jtilde q (a, v)).2)) ∧
      ∀ P : PeriodicOrbit E Q, IsReebOrbit H P → ∀ γ ∈ P.reps,
        ∃ (hγ : ContDiff ℝ ∞ fun u : ℝ => φ (γ.1 u)) (hper : ∀ u : ℝ, φ (γ.1 ((u + 1 : ℝ) : AddCircle (1 : ℝ))) = φ (γ.1 u)),
          ∀ (a : ℂ), a ≠ 0 → ‖a‖ < 1 / 4 → ∀ cx mx cy my : ℝ, cy = cx + P.T * glLength a →
            ((my : ℝ) : AddCircle (1 : ℝ)) = ((mx + P.k * glTwist a : ℝ) : AddCircle (1 : ℝ)) →
            ∀ (j : ℕ) (h : glSc ι 3 δ h0 hmono j), ∃ G : ℝ × ℝ → Tgt ι, Continuous G ∧ (∀ s t, G (s, t + 1) = G (s, t)) ∧
              (∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
                (modZ 3 δ h0.le hmono (glLength a)).vfn (glueZ 3 δ h0.le hmono hβ (glLength a) (glTwist a) j h) y = G y) ∧
              ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength a) →
                (modZ 2 δ h0.le hmono (glLength a)).vfn (glueZ 2 δ h0.le hmono hβ (glLength a) (glTwist a) j
                  (crGlueOrbit hJ hγ hper P.k δ h0 hmono hβ a j (((cx, mx), (cy, my)), h))) y =
                dbarAt JV (fun y => (P.T * y.1 + cx, φ (γ.1 ((P.k * y.2 + mx : ℝ) : AddCircle (1 : ℝ)))) + G y) y := by
  obtain ⟨JV, hJ, h1, h2⟩ := IsReebOrbit.exists_isHol J hφ
  refine ⟨JV, hJ, h1, fun P hP γ hγ => ?_⟩
  obtain ⟨g1, g2, g3⟩ := h2 P hP γ hγ
  refine ⟨g1, g2, fun a ha ha' cx mx cy my hc hm j h => ?_⟩
  obtain ⟨G, e1, e2, e3⟩ := exists_rep_glueZ (h0 := h0.le) (hmono := hmono) (by norm_num) hβ (glLength a) (glTwist a) h
  refine ⟨G, e1, e2, e3, ?_⟩
  exact (glueZ_crGlueOrbit hJ (γ := fun u : ℝ => φ (γ.1 u)) g1 g2 P.k δ h0 hmono hβ g3 ha ha' hc hm h e1.continuousOn e2
    e3).2.1.mono fun y e hy => (e hy).2

end Reeb

/-! ## 4. An example -/

/-- The unit circle in `ℝ²`, the covering number `k = 2`, the period `T = 4π`, `a = 1/8`; `c^x = m^x = 0`, `c^y = TR`, `m^y = 0`. -/
example {β : ℝ → ℝ} (hβ : IsCutoff β) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) (h : glSc (Fin 2) 3 δ h0 hmono 0) :
    ∃ G : ℝ × ℝ → Tgt (Fin 2), Continuous G ∧ ∀ᵐ y ∂cyl, y.1 ∈ Ioo 0 (glLength (1 / 8)) →
      (modZ 2 δ h0.le hmono (glLength (1 / 8))).vfn (glueZ 2 δ h0.le hmono hβ (glLength (1 / 8)) (glTwist (1 / 8)) 0
        (crGlueOrbit contDiff_circleJ contDiff_circleLoop circleLoop_periodic 2 δ h0 hmono hβ (1 / 8) 0
          (((0, 0), (2 * Real.pi * (2 : ℕ) * glLength (1 / 8), 0)), h))) y =
        dbarAt circleJ (fun y => (2 * Real.pi * (2 : ℕ) * y.1 + 0, circleLoop ((2 : ℕ) * y.2 + 0)) + G y) y := by
  have ha : (1 / 8 : ℂ) ≠ 0 := by norm_num
  have ha' : ‖(1 / 8 : ℂ)‖ < 1 / 4 := by norm_num
  have hϑ : glTwist (1 / 8) = 0 := by
    have : Complex.arg (1 / 8 : ℂ) = 0 := by
      rw [show (1 / 8 : ℂ) = ((1 / 8 : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.arg_ofReal_of_nonneg (by norm_num)
    rw [glTwist, this]; simp
  obtain ⟨G, e1, e2, e3⟩ := exists_rep_glueZ (h0 := h0.le) (hmono := hmono) (by norm_num) hβ (glLength (1 / 8))
    (glTwist (1 / 8)) h
  refine ⟨G, e1, ?_⟩
  exact (glueZ_crGlueOrbit contDiff_circleJ contDiff_circleLoop circleLoop_periodic 2 δ h0 hmono hβ (circle_isHol 2) ha ha'
    (zero_add _).symm (by rw [hϑ]; simp) h e1.continuousOn e2 e3).2.1.mono fun y e hy => (e hy).2

end SFT.Orbit
