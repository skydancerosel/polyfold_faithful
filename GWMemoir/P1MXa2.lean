import GWMemoir.P1MXa1

/-!
# The local relation over `a′ = 0`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58), §3.1 and
Lemmas 3.14–3.17 (transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

The case `a′ = 0` of `GWMemoir.p1mx_pre_rel`, for two atlases and a far part `T` which satisfies the
relation only on the bands `σ < s < σ + 1` of the two necks.  No admissibility of the new section
is needed: in the chart `φ` at `e₂` the local addition is affine.

* `p1mx_ae_ext`: two continuous maps of the neck with the same readings almost everywhere agree;
* **`p1mx_pre_zero`**: the section with replaced necks is `η_T` below the cut, and satisfies
  `exp(η′) = g ∘ exp(η) ∘ D` on the neck `s > σ` of the main sphere and `exp(η′) = g ∘ exp(η)` on
  the neck `s > σ` of the ghost sphere;
* **`p1mx_pre_base`**: if `x′` satisfies the same relations and agrees with `T` below the cut, the
  new point is `x′`.
-/

open Set Filter Topology MeasureTheory Polyfold Polyfold.CylinderSobolev
open scoped ContDiff Manifold

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

noncomputable section

namespace GWMemoir

open Neck
open Neck.Trans257

local notation "φp" => extChartAt 𝓘(ℝ, E2) (pt 2 : S2)

/-- `y(s, t + 1) = y(s, t)`. -/
lemma p1mx_pt_per (s t : ℝ) : p1ng1Pt s (t + 1) = p1ng1Pt s t := by
  simp only [p1ng1Pt, expPolar_add_one]

lemma p1mx_continuous_pt : Continuous fun y : ℝ × ℝ => p1ng1Pt y.1 y.2 :=
  nodeU_continuous_chart_symm.comp (continuous_expPolar.comp (by fun_prop :
    Continuous fun y : ℝ × ℝ => (y.1 + 1, y.2)))

/-- **Equality almost everywhere of the readings on `s > b` gives equality there.** -/
lemma p1mx_ae_ext {f f' : S2 → S2} (hf : Continuous f) (hf' : Continuous f') {b : ℝ}
    (hs : ∀ s, b < s → ∀ t, f (p1ng1Pt s t) ∈ (φp).source)
    (hs' : ∀ s, b < s → ∀ t, f' (p1ng1Pt s t) ∈ (φp).source)
    (h : ∀ k : Fin 2, ∀ᵐ y ∂cyl, b < y.1 → crd (p1nexCast k) (φp (f (p1ng1Pt y.1 y.2))) =
      crd (p1nexCast k) (φp (f' (p1ng1Pt y.1 y.2)))) {s : ℝ} (hsb : b < s) (t : ℝ) :
    f (p1ng1Pt s t) = f' (p1ng1Pt s t) := by
  have hc : ∀ {f : S2 → S2}, Continuous f → (∀ s, b < s → ∀ t, f (p1ng1Pt s t) ∈ (φp).source) →
      ∀ k, ContinuousOn (fun y : ℝ × ℝ => crd k (φp (f (p1ng1Pt y.1 y.2))))
        (Ioo b (s + 1) ×ˢ univ) := fun {f} hf hs k => by
    have h1 : ContinuousOn (fun y : ℝ × ℝ => φp (f (p1ng1Pt y.1 y.2))) (Ioo b (s + 1) ×ˢ univ) :=
      (continuousOn_extChartAt (I := 𝓘(ℝ, E2)) (pt 2 : S2)).comp
        (hf.comp p1mx_continuous_pt).continuousOn fun y hy => hs _ hy.1.1 _
    exact (LinearMap.continuous_of_finiteDimensional (crd k)).comp_continuousOn h1
  refine (φp).injOn (hs s hsb t) (hs' s hsb t) (p1ng1_crd_inj fun k => ?_)
  obtain ⟨j, rfl⟩ := p1nexCast.surjective k
  exact p1nez_eq_of_ae (hc hf hs _) (hc hf' hs' _)
    (fun s t => by simp only [p1mx_pt_per]) (fun s t => by simp only [p1mx_pt_per])
    (by filter_upwards [h j] with y hy hy2 using hy hy2.1) (s, t) ⟨hsb, by linarith⟩

section Zero

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono)
variable {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ} {d : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The local relation over `a′ = 0`** for the section `η′` of `p1ng1Pre σ h bg T n`. -/
theorem p1mx_pre_zero (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 = 0)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hs0X' : B.s0 (glNodeX B) = 1) (hs0Y' : B.s0 (glNodeY B) = 1)
    {b₀ : (p1ndtD2 δ h0 hmono) 0}
    (hBg : ∀ (β : ℝ → ℝ) (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (hb₀ : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b₀).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b₀).2.2 = 0 ∧ ∃ wb : H (3 + 0) (hdm 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b₀).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {T : (p1NEuSc hB δ h0 hmono hDB) 0}
    {n : Fin p1mcN → (scPair δ h0 hmono) 0}
    (hS : ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h))
      (tr257_cylMap fun z => p1ncLfNm k1 k2 dm p (z - h))
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x.1 + b₀))) (n (p1nexCast k)))
    (hgc : Continuous g) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source) {S σ : ℝ} (hS1 : 1 ≤ S)
    (hOX : ∀ s, S ≤ s → ∀ t,
      φp (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (p1ng1Pt s t))) ∈ O)
    (hOY : ∀ s, S ≤ s → ∀ t,
      φp (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (p1ng1Pt s t))) ∈ O)
    (hσs : saSig hGC ≤ σ) (hσh : h + S ≤ σ)
    {ζ : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (p1NEta hA δ h0 hmono hD x) ζ)
    (hζ : ∀ z, ‖ζ z‖ ≤ 1 / 4) {D : S2 → S2} (hDc : Continuous D)
    (hDN : ∀ s, 1 ≤ s → ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    (hT : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (D (p1ng1Pt s t)))))
    (hTg : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (p1ng1Pt s t)))) :
    (∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') →
      p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs Hy.h_pos.le
        (p1ng1Bg δ h0 hmono b₀) T n) y = p1NEta hB δ h0 hmono hDB T y) ∧
    (∀ s, σ < s → ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC
        hσD hσs Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n)) (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (D (p1ng1Pt s t))))) ∧
    ∀ s, σ < s → ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC
        hσD hσs Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n)) (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (p1ng1Pt s t))) := by
  have hh := Hy.h_pos
  have hσh' : h + 1 ≤ σ := by linarith
  have hL := p1NLoc_affine
  have hxs := p1NEta_spec hA δ h0 hmono hD x
  set ηx := p1NEta hA δ h0 hmono hD x with hηx
  set ηT := p1NEta hB δ h0 hmono hDB T with hηT
  set xp := p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs hh.le (p1ng1Bg δ h0 hmono b₀) T n with hxp
  have hxsp := p1NEta_spec hB δ h0 hmono hDB xp
  set ηp := p1NEta hB δ h0 hmono hDB xp with hηp
  have hu : ∀ k, ∃ u : H (3 + 0) (hdm 0), qP δ h0 hmono 0 u = (n k).2.1 := fun k =>
    Submodule.mkQ_surjective _ _
  have hv : ∀ k, ∃ v : H (3 + 0) (hdm 0), qN δ h0 hmono 0 v = (n k).2.2 := fun k =>
    Submodule.mkQ_surjective _ _
  choose u hu using hu
  choose v hv using hv
  have hwb : ∀ k : Fin p1mcN, ∃ wb : H (3 + 0) (hdm 0),
      qP δ h0 hmono 0 wb = (p1ng1Bg δ h0 hmono b₀ k).2.1 ∧
        ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg k y := fun k => by
    obtain ⟨-, -, wb, e1, e2⟩ := hb₀ (p1nexCast.symm k)
    refine ⟨wb, e1, ?_⟩
    simpa only [Equiv.apply_symm_apply] using e2
  choose wb hwb1 hwb2 using hwb
  have hb1 : ∀ k, (p1ng1Bg δ h0 hmono b₀ k).1 = 0 := fun k => (hb₀ (p1nexCast.symm k)).1
  have hb2 : ∀ k, (p1ng1Bg δ h0 hmono b₀ k).2.2 = 0 := fun k => (hb₀ (p1nexCast.symm k)).2.1
  -- the values of the solution
  have hq := (measurePreserving_shT h 0).quasiMeasurePreserving
  have hqr := (measurePreserving_rfT h 0).quasiMeasurePreserving
  have hvX : ∀ k : Fin 2, ∀ᵐ y ∂cyl, σ < y.1 →
      (n (p1nexCast k)).1 + (vl (u (p1nexCast k))) (y.1 - h, y.2) =
        crd (p1nexCast k) (φp (g (p1NPre p1NLoc ηx (Sum.inl (D (p1ng1Pt y.1 y.2)))))) := fun k => by
    have e3 := p1ng1_zero_vals_X hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0X hL hN hζ hO hS1 b₀
      hBg k (hS k) hOX hDN (hu _) (hv _)
    filter_upwards [hq.ae e3, ae_snd_mem] with y f2 f4 hy
    have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by simp only [Neck.shT, rot_of_mem f4]
    rw [hsh] at f2
    have f2' := f2 (by simp only; linarith)
    simp only [sub_add_cancel] at f2'
    exact f2'
  have hvY : ∀ k : Fin 2, ∀ᵐ y ∂cyl, σ < y.1 →
      (n (p1nexCast k)).1 + (vl (v (p1nexCast k))) (rfT h 0 y) =
        crd (p1nexCast k) (φp (g (p1NPre p1NLoc ηx (Sum.inr (p1ng1Pt y.1 y.2))))) := fun k => by
    have e3 := p1ng1_zero_vals_Y hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0Y hL hN hxs.2.1 hζ
      hO hS1 b₀ hBg k (hS k) hOY (hu _) (hv _)
    filter_upwards [hqr.ae e3] with y f2 hy
    have hr1 : (rfT h 0 y).1 = h - y.1 := rfl
    have f2' := f2 (by rw [hr1]; linarith)
    obtain ⟨m, hm⟩ := rot_int y.2 0
    have hr2 : -(rfT h 0 y).2 = y.2 + (-m : ℤ) := by
      change -(rot y.2 0) = _
      rw [hm]; push_cast; ring
    have hpt : p1ng1Pt (h - (rfT h 0 y).1) (-(rfT h 0 y).2) = p1ng1Pt y.1 y.2 := by
      rw [hr1, hr2, p1ng1Pt, p1ng1Pt, expPolar_add_int, sub_sub_cancel]
    rwa [hpt] at f2'
  -- the readings of a section on the necks of the atlas `B`
  have hrdX : ∀ (η : Section E2 twoSpheres) (k : Fin p1mcN) {s : ℝ}, 1 ≤ s → ∀ t,
      neckConst (p1NAtlas B hB) (glNodeX B) k η + neckRep (p1NAtlas B hB) (glNodeX B) k η (s, t) +
        p1nf2Bg k (s, t) = crd k (φp (p1NPre p1NLoc η (Sum.inl (p1ng1Pt s t)))) :=
    fun η k s hs t => by
      rw [p1ng1_loc_inl η hs t, map_add, p1nez_rep_X hB hs0X' η k hs t]
      change _ + (crd k (tangentCoordChange 𝓘(ℝ, E2) (p1ng1Pt s t) (pt 2 : S2) (p1ng1Pt s t)
        (η (Sum.inl (p1ng1Pt s t)))) - _) + crd k (φp (p1ng1Pt s t)) = _
      ring
  have hrdY : ∀ (η : Section E2 twoSpheres) (k : Fin p1mcN) {s : ℝ}, 1 ≤ s → ∀ t,
      neckConst (p1NAtlas B hB) (glNodeY B) k η + neckRep (p1NAtlas B hB) (glNodeY B) k η (s, t) =
        crd k (φp (p1NPre p1NLoc η (Sum.inr (p1ng1Pt s t)))) := fun η k s hs t => by
      rw [p1ng1_loc_inr η, p1nez_rep_Y hB hs0Y' η k hs t]
      exact add_sub_cancel _ _
  have hpl : ∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') → ηp y = ηT y := fun hg' _ hy => by
    refine p1ng1_pre_low hB hDB hGC hσD hs0X' hs0Y' hσs hh.le hσh' T hu hv hb1 hwb1 hb2
      (fun k => ?_) (fun k => ?_) hg' hy
    · obtain ⟨j, rfl⟩ := p1nexCast.surjective k
      filter_upwards [hvX j, hwb2 (p1nexCast j)] with y f1 f2 hy
      have hy1 : 1 ≤ y.1 := by linarith [hy.1]
      rw [f1 hy.1, f2 (by linarith [hy.1]), ← hT y.1 hy y.2]
      exact (hrdX ηT _ hy1 y.2).symm
    · obtain ⟨j, rfl⟩ := p1nexCast.surjective k
      filter_upwards [hvY j] with y f1 hy
      have hy1 : 1 ≤ y.1 := by linarith [hy.1]
      rw [f1 hy.1, ← hTg y.1 hy y.2]
      exact (hrdY ηT _ hy1 y.2).symm
  have hlow : ∀ s, s < σ + 1 → ∀ t, p1nsHt (p1ng1Pt s t) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
    fun s hs t => (p1ng1_ht_pt_lt _ _).2 hs
  have hcp := p1ng1_continuous_pre hxsp.1
  have hcx := p1ng1_continuous_pre hxs.1
  have hsrcL : ∀ (η : Section E2 twoSpheres) {s : ℝ}, 1 ≤ s → ∀ t,
      p1NPre p1NLoc η (Sum.inl (p1ng1Pt s t)) ∈ (φp).source := fun η s hs t => by
    have hy := p1ng1_pt_ne s t
    have hx := p1ng_mem_source hy
    have h1 : ‖φp (p1ng1Pt s t)‖ < 1 := by linarith [p1ng1_norm_phi_pt hs t]
    change p1NLoc.ex ⟨p1ng1Pt s t, η (Sum.inl (p1ng1Pt s t))⟩ ∈ _
    rw [p1NLoc_chart hx (p1lCen_of_chart_lt hx h1)]
    exact (φp).map_target (by rw [S2_target]; exact mem_univ _)
  -- the points `D(y(s, t))`
  have hDs : ∀ s, σ < s → ∀ t, ∃ s' t', S ≤ s' ∧ D (p1ng1Pt s t) = p1ng1Pt s' t' := fun s hs t => by
    refine ⟨_, (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s - h, t)).2,
      (by linarith : S ≤ s - h).trans
      (p1ng1_re_zero Hy hp ha (y := (s - h, t)) (by simp only; linarith)), ?_⟩
    have := hDN (s - h) (by linarith) t
    rwa [sub_add_cancel] at this
  have key1 : ∀ s, σ + 1 < s → ∀ t, p1NPre p1NLoc ηp (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc ηx (Sum.inl (D (p1ng1Pt s t)))) := fun s hs t => by
    refine p1mx_ae_ext (b := σ + 1) (f := fun y => p1NPre p1NLoc ηp (Sum.inl y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inl (D y)))) (hcp.comp continuous_inl)
      (hgc.comp (hcx.comp (continuous_inl.comp hDc)))
      (fun s hs t => hsrcL ηp (by linarith) t) (fun s hs t => ?_) (fun k => ?_) hs t
    · obtain ⟨s', t', h1, h2⟩ := hDs s (by linarith) t
      have := hOs _ (hOX s' h1 t')
      rw [(φp).left_inv (hsrcL ηx (hS1.trans h1) t')] at this
      rwa [h2]
    · obtain ⟨e1, e2, -⟩ := p1ng1_pre_neck hB hDB hGC hσD hσs hh.le hσh' T (n := n)
        (p1nexCast k) (hu _) (hv _) (hb1 _) (hwb1 _) (hb2 _) (hwb2 _)
      filter_upwards [hvX k, hq.ae e2, ae_snd_mem] with y f1 f2 f4 hy
      have hsh : Neck.shT h 0 y = (y.1 - h, y.2) := by simp only [Neck.shT, rot_of_mem f4]
      rw [hsh] at f2
      have f2' := f2 (by simp only; linarith)
      simp only [sub_add_cancel] at f2'
      rw [← f1 (by linarith), f2', ← e1, ← add_assoc]
      exact (hrdX ηp _ (by linarith) y.2).symm
  have key2 : ∀ s, σ + 1 < s → ∀ t, p1NPre p1NLoc ηp (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc ηx (Sum.inr (p1ng1Pt s t))) := fun s hs t => by
    refine p1mx_ae_ext (b := σ + 1) (f := fun y => p1NPre p1NLoc ηp (Sum.inr y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inr y))) (hcp.comp continuous_inr)
      (hgc.comp (hcx.comp continuous_inr))
      (fun s hs t => p1ng1_inr_source ηp _) (fun s hs t => ?_) (fun k => ?_) hs t
    · have := hOs _ (hOY s (by linarith) t)
      rwa [(φp).left_inv (p1ng1_inr_source ηx _)] at this
    · obtain ⟨e1, -, e2⟩ := p1ng1_pre_neck hB hDB hGC hσD hσs hh.le hσh' T (n := n)
        (p1nexCast k) (hu _) (hv _) (hb1 _) (hwb1 _) (hb2 _) (hwb2 _)
      filter_upwards [hvY k, hqr.ae e2, ae_snd_mem] with y f1 f2 f4 hy
      have hr1 : (rfT h 0 y).1 = h - y.1 := rfl
      have f2' := f2 (by rw [hr1]; linarith)
      obtain ⟨m, hm⟩ := rot_int y.2 0
      have hr2 : -(rfT h 0 y).2 = y.2 + (-m : ℤ) := by
        change -(rot y.2 0) = _
        rw [hm]; push_cast; ring
      have hper : neckRep (p1NAtlas B hB) (glNodeY B) (p1nexCast k) ηp
          (h - (rfT h 0 y).1, -(rfT h 0 y).2) =
          neckRep (p1NAtlas B hB) (glNodeY B) (p1nexCast k) ηp (y.1, y.2) := by
        have hpp : p1ng1Pt (h - (rfT h 0 y).1) (-(rfT h 0 y).2) = p1ng1Pt y.1 y.2 := by
          rw [hr1, hr2, p1ng1Pt, p1ng1Pt, expPolar_add_int, sub_sub_cancel]
        have a1 := hrdY ηp (p1nexCast k) (s := h - (rfT h 0 y).1) (by rw [hr1]; linarith)
          (-(rfT h 0 y).2)
        rw [hpp, ← hrdY ηp (p1nexCast k) (by linarith : 1 ≤ y.1) y.2] at a1
        exact add_left_cancel a1
      have hcst : neckConst (p1NAtlas B hB) (glNodeY B) (p1nexCast k) ηp = (n (p1nexCast k)).1 :=
        (p1nez_const_Y hB hxsp.2.1 (p1nexCast k)).trans e1
      rw [← f1 (by linarith), f2']
      refine (hrdY ηp _ (by linarith) y.2).symm.trans ?_
      rw [hcst]
      exact congrArg (_ + ·) hper.symm
  refine ⟨hpl, fun s hs t => ?_, fun s hs t => ?_⟩
  · have hb1' : ∀ s ∈ Ioo σ (σ + 1), p1NPre p1NLoc ηp (Sum.inl (p1ng1Pt s t)) =
        g (p1NPre p1NLoc ηx (Sum.inl (D (p1ng1Pt s t)))) := fun s hs => by
      rw [← hT s hs t]
      exact congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inl (p1ng1Pt s t)), v⟩)
        (hpl (hlow s hs.2 t) (Or.inl rfl))
    have hcl := p1ng1_closed_pt (f := fun y => p1NPre p1NLoc ηp (Sum.inl y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inl (D y)))) (hcp.comp continuous_inl)
      (hgc.comp (hcx.comp (continuous_inl.comp hDc))) t
    rcases lt_trichotomy s (σ + 1) with h3 | h3 | h3
    · exact hb1' s ⟨hs, h3⟩
    · have hsub := hcl.closure_subset_iff.2 hb1'
      rw [closure_Ioo (by linarith : σ ≠ σ + 1)] at hsub
      exact hsub ⟨hs.le, h3.le⟩
    · exact key1 s h3 t
  · have hb1' : ∀ s ∈ Ioo σ (σ + 1), p1NPre p1NLoc ηp (Sum.inr (p1ng1Pt s t)) =
        g (p1NPre p1NLoc ηx (Sum.inr (p1ng1Pt s t))) := fun s hs => by
      rw [← hTg s hs t]
      exact congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inr (p1ng1Pt s t)), v⟩)
        (hpl (hlow s hs.2 t) (Or.inr rfl))
    have hcl := p1ng1_closed_pt (f := fun y => p1NPre p1NLoc ηp (Sum.inr y))
      (f' := fun y => g (p1NPre p1NLoc ηx (Sum.inr y))) (hcp.comp continuous_inr)
      (hgc.comp (hcx.comp continuous_inr)) t
    rcases lt_trichotomy s (σ + 1) with h3 | h3 | h3
    · exact hb1' s ⟨hs, h3⟩
    · have hsub := hcl.closure_subset_iff.2 hb1'
      rw [closure_Ioo (by linarith : σ ≠ σ + 1)] at hsub
      exact hsub ⟨hs.le, h3.le⟩
    · exact key2 s h3 t

end Zero

/-- **The new point at the base point.**  A point `x′` which agrees with `T` below the cut and
has the values of `P` on the necks `s > σ` is `P`. -/
theorem p1mx_pre_base {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))}
    (hB : IsStdNeck B) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    (hDB : P1NDense hB δ h0 hmono) {P x' : (p1NEuSc hB δ h0 hmono hDB) 0} {σ : ℝ}
    (h1 : ∀ y : S2, p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0) →
      p1NEta hB δ h0 hmono hDB P (Sum.inl y) = p1NEta hB δ h0 hmono hDB x' (Sum.inl y) ∧
      p1NEta hB δ h0 hmono hDB P (Sum.inr y) = p1NEta hB δ h0 hmono hDB x' (Sum.inr y))
    (h2 : ∀ s, σ < s → ∀ t,
      p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB P) (Sum.inl (p1ng1Pt s t)) =
        p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x') (Sum.inl (p1ng1Pt s t)) ∧
      p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB P) (Sum.inr (p1ng1Pt s t)) =
        p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB x') (Sum.inr (p1ng1Pt s t))) : P = x' := by
  refine p1ng1_eq_of_eta hB hDB fun y hy => ?_
  by_cases hyl : p1nsHt y < p1nsHt (p1ng1Pt (σ + 1) 0)
  · exact h1 y hyl
  have h2' : y ≠ -pt 2 := fun e => hyl (e ▸ p1ng1_ht_neg_lt _)
  have hne : nodeU_chart y ≠ 0 := fun e =>
    hy (by rw [← nodeSa_chi_symm_chi h2', e, nodeSa_chi_symm_zero])
  obtain ⟨q, hq, -⟩ := exists_expPolar_eq hne
  have e : y = p1ng1Pt (q.1 - 1) q.2 := by
    rw [p1ng1Pt, sub_add_cancel]
    exact (nodeSa_chi_symm_chi h2').symm.trans (by rw [← hq])
  have hs : σ < q.1 - 1 := by
    by_contra hlt
    exact hyl (e ▸ (p1ng1_ht_pt_lt _ _).2 (by linarith))
  rw [e]
  exact ⟨p1ng1_ex_inj _ (h2 _ hs _).1, p1ng1_ex_inj _ (h2 _ hs _).2⟩

end GWMemoir
