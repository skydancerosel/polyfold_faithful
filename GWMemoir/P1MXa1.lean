import GWMemoir.P1NN105

/-!
# The neck part of a transition as a local statement near the node

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 2.57 (p. 58), §3.1 and
Lemmas 3.14–3.17 (transitions between the charts of `Z̄_{0,3}(ℙ¹, [ℙ¹])` near nodal objects).

In `GWMemoir.P1NN100` the solution `n_k` of the equations of Theorem 2.57 is put into the necks of
a far part `T` which satisfies the relation `exp(η_T) = g ∘ exp(η) ∘ D` on all of the two spheres
below the cut.  For the transitions between a one-node chart and a corner chart the relation is
only available near the node: far from it the domain carries another neck.  This file proves the
local form, with two atlases (one for the source, one for the target): if the relation of `T` holds
on the band `σ < s < σ + 1` of the two necks, `y(s, t) = χ⁻¹(e^{−2π(s + 1 + it)})`, then

* the section with replaced necks is `η_T` below the cut (`p1mx_pre_low`), and
* **`p1mx_pre_rel`**: `⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η) ∘ D` at every `y(s, t)`,
  `σ < s < R(a′) − σ`.

`p1mx_const_X`, `p1mx_rep_X`, …: the neck data at the two nodal points do not depend on the atlas,
for atlases with the standard necks starting at `s₀ = 1`.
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

/-! ## 1. The neck data do not depend on the atlas -/

section Ind

variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)

lemma p1mx_const_X (η : Section E2 twoSpheres) (k : Fin p1mcN) :
    neckConst (p1NAtlas A hA) (glNodeX A) k η = neckConst (p1NAtlas B hB) (glNodeX B) k η := by
  have h1 : (p1NAtlas A hA).node (glNodeX A) = Sum.inl (pt 2) := p1nez_node_X
  have h2 : (p1NAtlas B hB).node (glNodeX B) = Sum.inl (pt 2) := p1nez_node_X
  simp only [neckConst]
  rw [h1, h2]

lemma p1mx_const_Y (η : Section E2 twoSpheres) (k : Fin p1mcN) :
    neckConst (p1NAtlas A hA) (glNodeY A) k η = neckConst (p1NAtlas B hB) (glNodeY B) k η := by
  have h1 : (p1NAtlas A hA).node (glNodeY A) = Sum.inr (pt 2) := p1nez_node_Y
  have h2 : (p1NAtlas B hB).node (glNodeY B) = Sum.inr (pt 2) := p1nez_node_Y
  simp only [neckConst]
  rw [h1, h2]

lemma p1mx_rep_X (h1 : A.s0 (glNodeX A) = 1) (h2 : B.s0 (glNodeX B) = 1)
    (η : Section E2 twoSpheres) (k : Fin p1mcN) {y : ℝ × ℝ} (hy : 1 ≤ y.1) :
    neckRep (p1NAtlas A hA) (glNodeX A) k η y = neckRep (p1NAtlas B hB) (glNodeX B) k η y :=
  (p1nez_rep_X hA h1 η k hy y.2).trans ((congrArg (_ - ·) (p1mx_const_X hA hB η k)).trans
    (p1nez_rep_X hB h2 η k hy y.2).symm)

lemma p1mx_rep_Y (h1 : A.s0 (glNodeY A) = 1) (h2 : B.s0 (glNodeY B) = 1)
    (η : Section E2 twoSpheres) (k : Fin p1mcN) {y : ℝ × ℝ} (hy : 1 ≤ y.1) :
    neckRep (p1NAtlas A hA) (glNodeY A) k η y = neckRep (p1NAtlas B hB) (glNodeY B) k η y :=
  (p1nez_rep_Y hA h1 η k hy y.2).trans ((congrArg (_ - ·) (p1mx_const_Y hA hB η k)).trans
    (p1nez_rep_Y hB h2 η k hy y.2).symm)

end Ind

/-- **The partner of a neck point**: `c(a)/y(s, t) = y(R(a) − s, ϑ(a) − t)`. -/
lemma p1mx_inv_pt (a : ℂ) (s t : ℝ) :
    p1ng1Inv (nodeSa_c a) (p1ng1Pt s t) = p1ng1Pt (glLength a - s) (glTwist a - t) := by
  have hne : nodeU_chart (p1ng1Pt s t) ≠ 0 := by
    rw [p1ng1Pt, nodeSa_chi_chi_symm]; exact expPolar_ne_zero _
  rw [p1ng1_inv_of _ (p1ng1_pt_ne _ _) hne, p1ng1Pt, p1ng1Pt, nodeSa_chi_chi_symm, p1nez_c_div]

/-! ## 2. The local relation -/

section Rel

variable {g : S2 → S2} {Ge : E2 → E2} (hG : ContDiff ℝ ∞ (p1nexG Ge)) {β : ℝ → ℝ} (hβ : IsCutoff β)
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {κ Dw : ℝ} (hW : P1ndtWt δ κ Dw)
variable {A : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hA : IsStdNeck A)
  (hD : P1NDense hA δ h0 hmono)
variable {B : SectionAtlas (E := E2) twoSpheres (fun _ => (pt 2 : S2))} (hB : IsStdNeck B)
  (hDB : P1NDense hB δ h0 hmono) (hGC : GlueCharts B) (hσD : P1NSigDisc B)
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
variable {ε : ℝ} {V : Set W} {h : ℝ} {b k1 k2 dp dm : ℂ × W → ℂ} {M : ℝ}
variable {d d' : ℝ}

local notation "hdm" m => δ_nonneg δ h0 hmono m
local notation "vl" u => (valCLM (3 + 0) (δ_nonneg δ h0 hmono 0) u : ℝ × ℝ → ℝ)

/-- **The local relation of the glued maps for the section with replaced necks**, `a, a′ ≠ 0`.
`x` is the source section in the atlas `A` (gluing parameter `b(p) = a`), `T` the far part in the
atlas `B`, `n_k` the solutions of the equations of Theorem 2.57, `η′` the section of
`p1ng1Pre σ h bg T n` (parameter `p.1 = a′`).  If `D` is the inverse neck map on the neck,
`D(c(a′)/z) = c(a)/C(z)`, and the section of `T` satisfies the relation on the bands
`σ < s < σ + 1` of the two necks, then `η′ = η_T` below the height of `y(σ + 1, 0)` and
`⊕_{a′} exp(η′) = g ∘ ⊕_a exp(η_x) ∘ D` at `y(s, t)`, `σ < s < R(a′) − σ`. -/
theorem p1mx_pre_rel (Hy : p1ncLfHyp ε V h b k1 k2 dp dm M) {p : ℂ × W}
    (hp : p ∈ tr257_dom ε V) (ha : p.1 ≠ 0) (ha2 : ‖p.1‖ < 1 / 2)
    (hs0X : A.s0 (glNodeX A) = 1) (hs0Y : A.s0 (glNodeY A) = 1)
    (hs0X' : B.s0 (glNodeX B) = 1) (hs0Y' : B.s0 (glNodeY B) = 1)
    (hgc : Continuous g) {O : Set E2} (hO : ∀ v ∈ O, Ge v = φp (g ((φp).symm v)))
    (hOs : ∀ v ∈ O, g ((φp).symm v) ∈ (φp).source)
    {b₀ : (p1ndtD2 δ h0 hmono) 0}
    (hBg : ∀ (R ϑ : ℝ) (j : Fin 2), ∀ᵐ y ∂cyl,
      p1ndtGl β δ h0 hmono R ϑ b₀ j y = p1nf2BgGl β R (p1nexCast j) y)
    (hb₀ : ∀ j : Fin 2, (p1nexQk δ h0 hmono j 0 b₀).1 = 0 ∧
      (p1nexQk δ h0 hmono j 0 b₀).2.2 = 0 ∧ ∃ wb : H (3 + 0) (hdm 0),
        qP δ h0 hmono 0 wb = (p1nexQk δ h0 hmono j 0 b₀).2.1 ∧
          ∀ᵐ y ∂cyl, 1 < y.1 → (vl wb) y = p1nf2Bg (p1nexCast j) y)
    {x : (p1NEuSc hA δ h0 hmono hD) 0} {T : (p1NEuSc hB δ h0 hmono hDB) 0}
    {n : Fin p1mcN → (scPair δ h0 hmono) 0} {fm : ℝ × ℝ → ℝ × ℝ}
    (hS : ∀ k : Fin 2, tr257_Solves δ h0 hmono hβ hβ (h257_α h p.1) (b p)
      (tr257_cylMap fun z => p1ncLfNp k1 k2 dp p (z + h)) fm
      (p1nexQk δ h0 hmono k 0
        (p1ndtXi hG hβ δ h0 hmono hW (b p, p1nexNB δ h0 hmono 0 x.1 + b₀))) (n (p1nexCast k)))
    {S σ : ℝ} (hS1 : 1 ≤ S) (hσs : saSig hGC ≤ σ) (hσh : h + S ≤ σ)
    {ζ ζ' : twoSpheres.S → E2} (hN : P1NGluNeck 1 d (p1NEta hA δ h0 hmono hD x) ζ)
    (hOn : ∀ s, S ≤ s → s ≤ glLength (b p) - S → ∀ t,
      φp (p1NGl β (b p) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) (p1ng1Pt s t)) ∈ O)
    (hN' : P1NGluNeck 1 d' (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs
      Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n)) ζ')
    {D C : S2 → S2} (hDc : Continuous D)
    (hDN : ∀ s ∈ Ioo 0 (glLength (h257_α h p.1)), ∀ t,
      D (p1ng1Pt (s + h) t) = p1ng1Pt (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).1
        (p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s, t)).2)
    (hDC : ∀ z, D (p1ng1Inv (nodeSa_c p.1) z) = p1ng1Inv (nodeSa_c (b p)) (C z))
    {b₂ : ℝ} (hb₂ : b₂ + 1 ≤ glLength (b p) / 2) (hσR : σ + 1 + 1 ≤ glLength p.1 / 2)
    (h1 : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (D (p1ng1Pt s t)) < p1nsHt (p1ng1Pt b₂ 0))
    (h2 : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1nsHt (C (p1ng1Pt s t)) < p1nsHt (p1ng1Pt b₂ 0))
    (hT : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inl (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inl (D (p1ng1Pt s t)))))
    (hTg : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB T)
        (Sum.inr (p1ng1Pt s t)) =
      g (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x) (Sum.inr (C (p1ng1Pt s t)))))
    (hGl : Continuous (p1NGl β (b p) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)))) :
    (∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') →
      p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs Hy.h_pos.le
        (p1ng1Bg δ h0 hmono b₀) T n) y = p1NEta hB δ h0 hmono hDB T y) ∧
    ∀ s ∈ Ioo σ (glLength p.1 - σ), ∀ t,
      p1NGl β p.1 (p1NPre p1NLoc (p1NEta hB δ h0 hmono hDB (p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs
        Hy.h_pos.le (p1ng1Bg δ h0 hmono b₀) T n))) (p1ng1Pt s t) =
      g (p1NGl β (b p) (p1NPre p1NLoc (p1NEta hA δ h0 hmono hD x)) (D (p1ng1Pt s t))) := by
  have hL := p1NLoc_affine
  have hh := Hy.h_pos
  have hσh' : h + 1 ≤ σ := by linarith
  have hbne := Hy.b_ne p hp ha
  have hblt := Hy.b_lt p hp
  obtain ⟨hlen, htw⟩ := p1nf2_len Hy hp ha
  have hxs := p1NEta_spec hA δ h0 hmono hD x
  set ηx := p1NEta hA δ h0 hmono hD x with hηx
  set ηT := p1NEta hB δ h0 hmono hDB T with hηT
  set xp := p1ng1Pre hB δ h0 hmono hDB hGC hσD hσs hh.le (p1ng1Bg δ h0 hmono b₀) T n with hxp
  have hxs' := p1NEta_spec hB δ h0 hmono hDB xp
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
  have hσR' : σ + 1 - h + 1 ≤ glLength (h257_α h p.1) / 2 := by rw [hlen] at hσR; linarith
  have hvals := fun k : Fin 2 => p1ng1_neck_vals hG hβ δ h0 hmono hW hA Hy hp ha hxs.2.2.1 hs0X
    hs0Y hL hN hxs.2.1 hO hS1 hOn b₀ hBg k (hS k) hDN (hu (p1nexCast k)) (hv (p1nexCast k))
  -- the relation of `T` on the overlap
  have hTX : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc ηT (Sum.inl (p1ng1Pt s t)) =
      g (p1NGl β (b p) (p1NPre p1NLoc ηx) (D (p1ng1Pt s t))) := fun s hs t => by
    rw [hT s hs t, p1ng1_gl_low hβ _ hb₂ (h1 s hs t)]
  have hTY : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NPre p1NLoc ηT (Sum.inr (p1ng1Pt s t)) =
      g (p1NGl β (b p) (p1NPre p1NLoc ηx) (D (p1ng1Inv (nodeSa_c p.1) (p1ng1Pt s t)))) :=
    fun s hs t => by
      rw [hTg s hs t, hDC, p1ng1_gl_ghost hβ hL hN hbne hblt hb₂ (h2 s hs t)]
  have hX : ∀ k : Fin 2, _ := fun k => p1ng1_overlap_X hβ δ h0 hmono hB hs0X' (g := g)
    (a := b p) (η := ηx) (ηT := ηT) hh hS1 k (hvals k) (hwb2 (p1nexCast k)) hσh hσR' hTX
  have hY : ∀ k : Fin 2, _ := fun k => p1ng1_overlap_Y hβ δ h0 hmono hB hs0Y' (g := g)
    (a := b p) (η := ηx) (ηT := ηT) hh hlen htw hS1 k (hvals k) hσh hσR' hTY
  have hpl : ∀ {g' : S2}, p1nsHt g' < p1nsHt (p1ng1Pt (σ + 1) 0) → ∀ {y : twoSpheres.S},
      (y = Sum.inl g' ∨ y = Sum.inr g') → ηp y = ηT y := fun hg' _ hy =>
    p1ng1_pre_low hB hDB hGC hσD hs0X' hs0Y' hσs hh.le hσh' T hu hv hb1 hwb1 hb2
      (fun k => by simpa only [Equiv.apply_symm_apply] using hX (p1nexCast.symm k))
      (fun k => by simpa only [Equiv.apply_symm_apply] using hY (p1nexCast.symm k)) hg' hy
  refine ⟨hpl, ?_⟩
  -- the neck
  have hK : ∀ s ∈ Ioo (σ + 1) (glLength p.1 - (σ + 1)), ∀ t,
      p1NGl β p.1 (p1NPre p1NLoc ηp) (p1ng1Pt s t) =
        g (p1NGl β (b p) (p1NPre p1NLoc ηx) (D (p1ng1Pt s t))) := by
    intro s hs t
    have hS2 : 1 ≤ σ + 1 - h := by linarith
    have hs' : s - h ∈ Ioo (σ + 1 - h) (glLength (h257_α h p.1) - (σ + 1 - h)) := by
      rw [hlen] at hs; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hs0 : s - h ∈ Ioo 0 (glLength (h257_α h p.1)) :=
      ⟨by linarith [hs'.1], by linarith [hs'.2]⟩
    obtain ⟨r1, r2⟩ := p1ng1_re_bounds Hy hp ha hS2 (y := (s - h, t)) hs'
    set r := p1neyRe (fun z => p1ncLfNp k1 k2 dp p (z + h)) (s - h, t) with hr
    have hDs : D (p1ng1Pt s t) = p1ng1Pt r.1 r.2 := by
      have := hDN (s - h) hs0 t
      rwa [sub_add_cancel] at this
    have g1 := p1ng1_gl_source hN β (b p) (hS2.trans r1) r.2
    have g2 := hOn r.1 (by linarith) (by linarith) r.2
    have hsrc : g (p1NGl β (b p) (p1NPre p1NLoc ηx) (p1ng1Pt r.1 r.2)) ∈ (φp).source := by
      have := hOs _ g2
      rwa [(φp).left_inv g1] at this
    rw [hDs]
    refine (φp).injOn (p1ng1_gl_source hN' β p.1 (by linarith [hs.1]) t) hsrc ?_
    refine p1ng1_crd_inj fun k' => ?_
    obtain ⟨k, rfl⟩ := p1nexCast.surjective k'
    obtain ⟨e1, e2, e3⟩ := p1ng1_pre_neck hB hDB hGC hσD hσs hh.le hσh' T (n := n)
      (p1nexCast k) (hu _) (hv _) (hb1 _) (hwb1 _) (hb2 _) (hwb2 _)
    obtain ⟨Vo, hVo⟩ : ∃ Vo : H (3 + 0) (hdm 0),
        qZ δ h0 hmono (R := glLength (h257_α h p.1)) 0 Vo =
          (Phi δ h0 hmono hβ (two_le_glLength (p1ney_alpha Hy hp ha).1 (p1ney_alpha Hy hp ha).2)
            (glTwist (h257_α h p.1)) 0 (n (p1nexCast k))).1 := Submodule.mkQ_surjective _ _
    have key := p1nf2_neck_chart hG hβ hβ δ h0 hmono hW hA Hy hp ha hxs.1 hxs.2.2.1 b₀
      (B := fun j => p1nf2BgGl β (glLength (b p)) (p1nexCast j))
      (fun j => (p1nf2_continuous_bgGl hβ _ _).continuousOn)
      (fun j s t => p1nf2_bgGl_per _ _ s t)
      (fun j => by filter_upwards [hBg (glLength (b p)) (glTwist (b p)) j] with y hy _ using hy)
      (fun j y hy1 _ => p1nf2_bgGl_eq _ _ hy1) k (hS k) hVo hxs'.1 (hu _) (hv _) hS2
      ((p1mx_const_X hA hB _ _).trans e1)
      (by
        filter_upwards [e2] with y f1 hy
        rw [f1 hy, p1mx_rep_X hA hB hs0X hs0X' _ _ (by simp only; linarith)])
      (by
        filter_upwards [e3] with y f1 hy
        rw [f1 hy, p1mx_rep_Y hA hB hs0Y hs0Y' _ _ (by simp only; linarith)])
      hs0X hs0Y hL le_rfl hN hxs.2.1 hN' hxs'.2.1 hs' t
    rw [sub_add_cancel] at key
    refine (key.trans ?_)
    have g3 := (hO _ g2).trans (congrArg (fun q => φp (g q)) ((φp).left_inv g1))
    exact (congrFun (p1nexG_C Ge _) k).trans (congrArg (crd (p1nexCast k)) g3)
  -- the two bands
  have hlow : ∀ s, s < σ + 1 → ∀ t, p1nsHt (p1ng1Pt s t) < p1nsHt (p1ng1Pt (σ + 1) 0) :=
    fun s hs t => (p1ng1_ht_pt_lt _ _).2 hs
  have hb1' : ∀ s ∈ Ioo σ (σ + 1), ∀ t, p1NGl β p.1 (p1NPre p1NLoc ηp) (p1ng1Pt s t) =
      g (p1NGl β (b p) (p1NPre p1NLoc ηx) (D (p1ng1Pt s t))) := fun s hs t => by
    rw [p1ng1_gl_low hβ _ hσR (hlow s hs.2 t), ← hTX s hs t]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inl (p1ng1Pt s t)), v⟩)
      (hpl (hlow s hs.2 t) (Or.inl rfl))
  have hb2' : ∀ s ∈ Ioo (glLength p.1 - (σ + 1)) (glLength p.1 - σ), ∀ t,
      p1NGl β p.1 (p1NPre p1NLoc ηp) (p1ng1Pt s t) =
      g (p1NGl β (b p) (p1NPre p1NLoc ηx) (D (p1ng1Pt s t))) := fun s hs t => by
    have hs' : glLength p.1 - s ∈ Ioo σ (σ + 1) := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have e : p1ng1Pt s t = p1ng1Inv (nodeSa_c p.1)
        (p1ng1Pt (glLength p.1 - s) (glTwist p.1 - t)) := by
      rw [p1mx_inv_pt, sub_sub_cancel, sub_sub_cancel]
    rw [e, ← hTY _ hs' _, p1ng1_gl_ghost hβ hL hN' ha ha2 hσR (hlow _ hs'.2 _)]
    exact congrArg (fun v : E2 => p1NLoc.ex ⟨p1NFold (Sum.inr _), v⟩)
      (hpl (hlow _ hs'.2 _) (Or.inr rfl))
  intro s hs t
  have hGl' : Continuous (p1NGl β p.1 (p1NPre p1NLoc ηp)) :=
    p1ng1_continuous_gl hxs'.1 hN' hβ ha ha2
  have hcl := p1ng1_closed_pt hGl' (hgc.comp (hGl.comp hDc)) t
  rcases lt_trichotomy s (σ + 1) with h3 | h3 | h3
  · exact hb1' s ⟨hs.1, h3⟩ t
  · have hsub := hcl.closure_subset_iff.2 (fun s hs => hb1' s hs t)
    rw [closure_Ioo (by linarith : σ ≠ σ + 1)] at hsub
    exact hsub ⟨by linarith [hs.1], h3.le⟩
  rcases lt_trichotomy s (glLength p.1 - (σ + 1)) with h4 | h4 | h4
  · exact hK s ⟨h3, h4⟩ t
  · have hsub := hcl.closure_subset_iff.2 (fun s hs => hb2' s hs t)
    rw [closure_Ioo (by linarith : glLength p.1 - (σ + 1) ≠ glLength p.1 - σ)] at hsub
    exact hsub ⟨h4.ge, hs.2.le⟩
  · exact hb2' s ⟨h4, hs.2⟩ t

end Rel

end GWMemoir
