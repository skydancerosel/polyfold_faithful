import SFT.SectionIndex.ChernAmbient
import SFT.SectionIndex.IndexSummary

/-!
# The first Chern number and a global frame of the contact planes

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.7, Proposition 1.7.1; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

Let `ξ = ker λ` have a smooth complex linear frame `f_q : ℂ^{n-1} → ξ_q` over the whole of `Q`. If the trivializations of the periodic orbits are those given by `f`, then the first Chern number relative to these trivializations is `0` for every map
to `ℝ × Q` with ends at periodic orbits, with nodes and components of arbitrary genus: `(z, v) ↦ (Re z, Im z R + f v)` is a frame of `u^* T(ℝ × Q)` over the whole surface.

* `IsContactFrame`: the global frame; `cfG`: the frame of `T(ℝ × Q)`; `exists_cfExt`: its smooth extension along an embedding of `Q`.
* **`OrbitData.c1_eq_zero`**: `c₁ = 0`.
* **`Building.hasIndexNumber_of_contactFrame`**: if moreover the orbits have the index `0` in these trivializations, then the number of the index formula is `(n - 3)(E - #Γ₊ - #Γ₋) + 2 r`, for every building, with several floors, nodes and components of arbitrary genus.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.style.longLine false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff RealInnerProductSpace
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient tanMap SumV sumCS sumE SmLoop sumSmLoop)
open SFT.Fredholm (iStr)
open SFT.Fredholm.AsymMap (linv linv_spec linv_apply)
open SFT.EndSystem.EndBundle SFT.Global

noncomputable section

namespace SFT

local notation "S¹" => AddCircle (1 : ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ}

/-- **A global frame of `ξ = ker λ`**: complex linear isomorphisms `f_q : ℂ^{n-1} → ξ_q`, which are smooth in `q`, written with an embedding `Φ`. -/
structure IsContactFrame (J : H.CompatibleJ) (Φ : Q → ι → ℝ) (f : Q → GWMemoir.StdE (n - 1) →L[ℝ] E) : Prop where
  mem : ∀ q v, f q v ∈ H.xi q
  inj : ∀ q, Injective (f q)
  surj : ∀ q, ∀ η ∈ H.xi q, ∃ v, f q v = η
  cplx : ∀ q v, J.J q (f q v) = f q ((stdCS (n - 1)).J v)
  smooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, GWMemoir.StdE (n - 1) →L[ℝ] (ι → ℝ)) ∞ fun q => (tanMap E Φ q ∘L f q : GWMemoir.StdE (n - 1) →L[ℝ] (ι → ℝ))

variable (𝒜 : Ambient J Φ) {f : Q → GWMemoir.StdE (n - 1) →L[ℝ] E}

variable (H Φ f) in
/-- **The frame `(z, v) ↦ (Re z, Im z R + f v)` of `T(ℝ × Q)`**, in `ℝ × ℝ^ι`. -/
def cfG (q : Q) : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ) :=
  ((Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ (GWMemoir.StdE (n - 1))).prod
    ((Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ (GWMemoir.StdE (n - 1))).smulRight (tanMap E Φ q (H.reeb q)) + (tanMap E Φ q ∘L f q) ∘L ContinuousLinearMap.snd ℝ ℂ (GWMemoir.StdE (n - 1)))) ∘L
    (sumE (GWMemoir.StdE (n - 1)) : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℂ × GWMemoir.StdE (n - 1))

lemma cfG_apply (q : Q) (z : SumV (GWMemoir.StdE (n - 1))) :
    cfG H Φ f q z = ((sumE _ z).1.re, tanMap E Φ q ((sumE _ z).1.im • H.reeb q + f q (sumE _ z).2)) := by
  rw [map_add, map_smul]; rfl

variable (hf : IsContactFrame J Φ f)
include hf

namespace IsContactFrame

include 𝒜 in
lemma injective_cfG (q : Q) : Injective (cfG H Φ f q) := fun z w h => by
  rw [cfG_apply, cfG_apply] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have h3 := 𝒜.injective_tan q h2
  have h4 : (sumE _ z).1.im = (sumE _ w).1.im := by
    have h5 := congrArg (fun v => H.lam q ![v]) h3
    simpa only [H.lam_add, H.lam_smul, H.lam_reeb, H.mem_xi.1 (hf.mem q _), mul_one, add_zero] using h5
  rw [h4] at h3
  exact SFT.Fredholm.sumV_ext (Complex.ext h1 h4) (hf.inj q (add_left_cancel h3))

lemma aP_cfG (q : Q) (z : SumV (GWMemoir.StdE (n - 1))) : 𝒜.aP (Φ q) (cfG H Φ f q z) = cfG H Φ f q z := by
  rw [cfG_apply]; exact 𝒜.aP_tv _ _

lemma exists_cfG (q : Q) (w : ℝ × (ι → ℝ)) : ∃ z, cfG H Φ f q z = 𝒜.aP (Φ q) w := by
  obtain ⟨b, ξ, h⟩ := 𝒜.exists_tv (q := q) w
  obtain ⟨v, hv⟩ := hf.surj q _ (H.sub_mem_xi q ξ)
  refine ⟨(sumE _).symm (⟨b, H.lam q ![ξ]⟩, v), ?_⟩
  rw [cfG_apply, ContinuousLinearEquiv.apply_symm_apply, h]
  change (b, tanMap E Φ q (H.lam q ![ξ] • H.reeb q + f q v)) = (b, tanMap E Φ q ξ)
  rw [hv, add_sub_cancel]

lemma aK_cfG (q : Q) (z : SumV (GWMemoir.StdE (n - 1))) : 𝒜.aK (Φ q) (cfG H Φ f q z) = cfG H Φ f q ((sumCS (stdCS (n - 1))).J z) := by
  have h1 : sumE _ ((sumCS (stdCS (n - 1))).J z) = (iStr.J (sumE _ z).1, (stdCS (n - 1)).J (sumE _ z).2) := SFT.Fredholm.sumE_sumMap _ _ _
  have h2 : iStr.J (sumE _ z).1 = Complex.I * (sumE _ z).1 := rfl
  change 𝒜.A (Φ q) (𝒜.aP (Φ q) (cfG H Φ f q z)) = _
  rw [hf.aP_cfG 𝒜, cfG_apply, cfG_apply, 𝒜.ext_A, J.Jtilde_eq q _ _ (hf.mem q _), h1, h2, hf.cplx]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]

include 𝒜 in
lemma contMDiff_cfG : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ)) ∞ (cfG H Φ f) := by
  have hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) ∞ fun q => tanMap E Φ q (H.reeb q) := by
    have h1 : ContDiff ℝ ∞ fun w => (𝒜.A w (1, 0)).2 := contDiff_snd.comp (𝒜.smooth_A.clm_apply contDiff_const)
    refine (h1.contMDiff.comp 𝒜.emb.contMDiff).congr fun q => ?_
    change _ = (𝒜.A (Φ q) (1, 0)).2
    rw [𝒜.A_one]
  let T : (ι → ℝ) × (GWMemoir.StdE (n - 1) →L[ℝ] (ι → ℝ)) → SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ) := fun p =>
    (ContinuousLinearMap.inl ℝ ℝ (ι → ℝ) ∘L (Complex.reCLM ∘L ContinuousLinearMap.fst ℝ ℂ (GWMemoir.StdE (n - 1))) +
      ContinuousLinearMap.inr ℝ ℝ (ι → ℝ) ∘L ((Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ (GWMemoir.StdE (n - 1))).smulRight p.1 + p.2 ∘L ContinuousLinearMap.snd ℝ ℂ (GWMemoir.StdE (n - 1)))) ∘L
      (sumE (GWMemoir.StdE (n - 1)) : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℂ × GWMemoir.StdE (n - 1))
  have hT : ContDiff ℝ ∞ T := by
    refine (contDiff_const.add (contDiff_const.clm_comp (ContDiff.add ?_ (contDiff_snd.clm_comp contDiff_const)))).clm_comp contDiff_const
    exact (ContinuousLinearMap.smulRightL ℝ (ℂ × GWMemoir.StdE (n - 1)) (ι → ℝ) (Complex.imCLM ∘L ContinuousLinearMap.fst ℝ ℂ (GWMemoir.StdE (n - 1)))).contDiff.comp contDiff_fst
  refine (hT.contMDiff.comp (hR.prodMk_space hf.smooth)).congr fun q => ContinuousLinearMap.ext fun z => ?_
  refine Prod.ext ?_ ?_
  · exact (add_zero _).symm
  · exact (zero_add _).symm

/-- **The frame and its inverse extend smoothly** to `ℝ^ι`. -/
theorem exists_cfExt : ∃ (G : (ι → ℝ) → SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ)) (L : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))),
    ContDiff ℝ ∞ G ∧ ContDiff ℝ ∞ L ∧ (∀ q, G (Φ q) = cfG H Φ f q) ∧ (∀ q v, L (Φ q) (cfG H Φ f q v) = v) ∧ ∀ q w, cfG H Φ f q (L (Φ q) w) = 𝒜.aP (Φ q) w := by
  have hg := hf.contMDiff_cfG 𝒜
  obtain ⟨U, hU, h1, h2, -⟩ := linv_spec (F := GWMemoir.StdE (n - 1)) (ι := ι)
  have hl : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))) ∞ fun q => (linv (cfG H Φ f q) ∘L 𝒜.aP (Φ q) : ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))) := fun q => by
    have a1 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))) ∞ (fun q => linv (cfG H Φ f q)) q :=
      ((h2.contDiffAt (hU.mem_nhds (h1 _ (hf.injective_cfG 𝒜 q)))).contMDiffAt).comp q (hg q)
    exact a1.clm_comp ((𝒜.contDiff_aP.contMDiff.comp 𝒜.emb.contMDiff) q)
  obtain ⟨G, g1, g2⟩ := exists_contDiff_extension 𝒜.emb hg
  obtain ⟨L, l1, l2⟩ := exists_contDiff_extension 𝒜.emb hl
  refine ⟨G, L, g1, l1, g2, fun q v => ?_, fun q w => ?_⟩
  · rw [l2]
    change linv _ (𝒜.aP (Φ q) _) = v
    rw [hf.aP_cfG 𝒜]; exact linv_apply (hf.injective_cfG 𝒜 q) v
  · rw [l2]
    obtain ⟨z, hz⟩ := hf.exists_cfG 𝒜 q w
    change cfG H Φ f q (linv _ (𝒜.aP (Φ q) w)) = _
    rw [← hz, linv_apply (hf.injective_cfG 𝒜 q)]

omit hf in
/-- **At a periodic orbit it is the frame of the special coordinates**, if these are given by `f`. -/
lemma cfG_loop {P : PeriodicOrbit E Q} {ψ : SpecialCoord J (stdCS (n - 1))} (hP : IsReebOrbit H P) (hψ : ψ.IsFor P) (h : ∀ (s : ℝ) v, ψ.D (s, 0) (0, v) = f (ψ.loop (s : S¹)) v) (r : ℝ) :
    cfG H Φ f (ψ.loop (r : S¹)) = oG 𝒜 P ψ r := ContinuousLinearMap.ext fun z => by
  rw [oG, SFT.Fredholm.orbG_apply 𝒜 hP hψ, cfG_apply, show (P.k * 0 + r : ℝ) = r by ring, h]

end IsContactFrame

/-! ## 2. The first Chern number -/

namespace OrbitData

variable {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} (𝒪 : OrbitData W J a u) (h : W.IsSmoothCylMap J.Jtilde a u)
  (hψ : ∀ x (s : ℝ) v, (𝒪.ψ x).D (s, 0) (0, v) = f ((𝒪.ψ x).loop (s : S¹)) v)
include hψ

/-- **Frames at the punctures and the additional points which agree in the limit with the global frame.** -/
theorem exists_frame_cf {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts) {G : (ι → ℝ) → SumV (GWMemoir.StdE (n - 1)) →L[ℝ] ℝ × (ι → ℝ)} (hG : ContDiff ℝ ∞ G)
    {L : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] SumV (GWMemoir.StdE (n - 1))} (g1 : ∀ q, G (Φ q) = cfG H Φ f q) (g2 : ∀ q v, L (Φ q) (cfG H Φ f q v) = v) (g3 : ∀ q w, cfG H Φ f q (L (Φ q) w) = 𝒜.aP (Φ q) w)
    (x : (W.addP hZ hd).Γ) : ∃ Θ : ((mapBundle 𝒜 h).addP hZ hd).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u), 𝒪.IsFrameAt 𝒜 h hZ hd x Θ ∧
      Asy (fun m => W.w m x.1) (fun p => Θ.Λ' (X.polar Θ.φ p) ∘L G (Φ (u (X.polar Θ.φ p)))) fun _ => ContinuousLinearMap.id ℝ _ := by
  have hA := isZeroOrder_mapTerm 𝒜 h
  have hw : ∀ m, 0 ≤ W.w m x.1 := fun m => (W.w_pos m x.1).le
  have hx' : x.1 ∈ (W.addP hZ hd).pts := Or.inl x.2
  by_cases hx : x.1 ∈ W.Γ
  · obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := 𝒪.exists_asymForm_eq 𝒜 h ⟨x.1, hx⟩
    obtain ⟨Θ, c1, c2, c3, c4, c5, -, c7⟩ := (Ψ.addP hZ hd).exists_frame_asy (isZeroOrder_addP hZ hd hA) hx'
    have hz : x.1 ∉ Z := fun hz => disjoint_left.1 (disjoint_punct hd) hx hz
    have hE := 𝒪.end_ ⟨x.1, hx⟩
    have hu := (h.eventually x.1).2
    have hF := 𝒪.isFor ⟨x.1, hx⟩
    have c5' : Θ.φ = 𝒪.φ ⟨x.1, hx⟩ := c5.trans h3
    refine ⟨Θ, ⟨c1, c2, c3.trans h1, fun _ => Subtype.ext (c4.trans h2), fun h' => absurd h' hz⟩, ?_⟩
    have e2 : Asy (fun m => W.w m x.1) (fun p => Θ.Λ' (X.polar Θ.φ p)) fun p => Ψ.L p.2 := by
      refine ⟨Θ.bdd' (by rw [c1]; exact hx'), bddEnd_loop Ψ.smooth_L Ψ.per_L, fun k m => ?_⟩
      have := c7 k m
      rw [c5]; exact this
    have e3 := (hE.end_.asy_emb 𝒜 hu).comp_loop (w := fun t => Φ ((𝒪.γ ⟨x.1, hx⟩).1 ((𝒪.ε ⟨x.1, hx⟩ * (𝒪.P ⟨x.1, hx⟩).k * t : ℝ) : S¹))) (hE.end_.smooth_loop 𝒜) hE.end_.per_loop hG
    rw [← c5'] at e3
    refine (e2.comp e3).congr (s := 0) (fun _ _ => rfl) fun p _ => ContinuousLinearMap.ext fun v => ?_
    change Ψ.L p.2 (G (Φ ((𝒪.γ ⟨x.1, hx⟩).1 ((𝒪.sk ⟨x.1, hx⟩ * p.2 : ℝ) : S¹))) v) = v
    rw [g1, h5, ← 𝒪.hψ, IsContactFrame.cfG_loop 𝒜 hE.reeb hF (hψ _)]
    exact oL_oG 𝒜 hE.reeb hF _ v
  · have hz : x.1 ∈ Z := x.2.resolve_left hx
    have hzp := notMem_pts hd hz
    obtain ⟨φ, hφ⟩ := X.exists_isHolChart x.1
    obtain ⟨Ψ, h1, h2, h3, h4, h5⟩ := exists_asymForm_const (B := mapBundle 𝒜 h) hZ hd hzp hA (sumCS (stdCS (n - 1))) hφ (g := cfG H Φ f (u x.1)) (l := L (Φ (u x.1)))
      (hf.aK_cfG 𝒜 (u x.1)) (g3 (u x.1)) (g2 (u x.1))
    obtain ⟨Θ, c1, c2, c3, c4, c5, -, c7⟩ := Ψ.exists_frame_asy (isZeroOrder_addP hZ hd hA) hx'
    refine ⟨Θ, ⟨c1, c2, c3.trans h1, fun h' => absurd h' hx, fun _ => Subtype.ext (c4.trans h2)⟩, ?_⟩
    have e2 : Asy (fun m => W.w m x.1) (fun p => Θ.Λ' (X.polar Θ.φ p)) fun p => Ψ.L p.2 := by
      refine ⟨Θ.bdd' (by rw [c1]; exact hx'), bddEnd_loop Ψ.smooth_L Ψ.per_L, fun k m => ?_⟩
      have := c7 k m
      rw [c5]; exact this
    have hs : SmNear (fun y => G (Φ (u y))) x.1 := smNear_coeff (h.coeff 𝒜 hG) hzp
    have e3 : Asy (fun m => W.w m x.1) (fun p => G (Φ (u (X.polar Θ.φ p)))) fun _ => G (Φ (u x.1)) := by
      rw [c5, h3]
      exact ⟨hs.bddEnd hφ, .const _, fun k m => hs.end_sub hφ k (hw m) (W.lt m x.1)⟩
    refine (e2.comp e3).congr (s := 0) (fun _ _ => rfl) fun p _ => ContinuousLinearMap.ext fun v => ?_
    change Ψ.L p.2 (G (Φ (u x.1)) v) = v
    rw [g1, h5]; exact g2 _ v

/-- **The first Chern number relative to the trivializations given by a global frame of `ξ` is `0`**, for every map with ends at periodic orbits. -/
theorem c1_eq_zero [Nonempty X.S] : 𝒪.c1 𝒜 h = 0 := by
  classical
  obtain ⟨Z, hZ, hd, hc, -⟩ := exists_regular_points W
  let _ : Fintype (W.addP hZ hd).Γ := (W.addP hZ hd).finite.fintype
  obtain ⟨G, L, hG, hL, g1, g2, g3⟩ := hf.exists_cfExt 𝒜
  choose Θ hΘ hasy using fun x => 𝒪.exists_frame_cf 𝒜 hf h hψ hZ hd hG g1 g2 g3 x
  obtain ⟨e₀, he₀⟩ := Global.exists_cx_equiv (CxE n) ((sumCS (stdCS (n - 1))).J : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] _) (sumCS (stdCS (n - 1))).sq (by rw [(sumCS (stdCS (n - 1))).finrank_eq, cdim_sum 𝒪])
  have he₀' : ∀ v, e₀.symm (Complex.I • v) = (sumCS (stdCS (n - 1))).J (e₀.symm v) := fun v => e₀.injective (by rw [he₀, e₀.apply_symm_apply, e₀.apply_symm_apply])
  let Gs : (ι → ℝ) → CxE n →L[ℝ] ℝ × (ι → ℝ) := fun w => G w ∘L (e₀.symm : CxE n →L[ℝ] SumV (GWMemoir.StdE (n - 1)))
  let Ls : (ι → ℝ) → ℝ × (ι → ℝ) →L[ℝ] CxE n := fun w => (e₀ : SumV (GWMemoir.StdE (n - 1)) →L[ℝ] CxE n) ∘L L w
  have sG : ContDiff ℝ ∞ Gs := hG.clm_comp contDiff_const
  have sL : ContDiff ℝ ∞ Ls := contDiff_const.clm_comp hL
  let 𝒢 : GlobalFrame (CxE n) (𝒪.mkFrames 𝒜 h hZ hd hΘ) :=
    { G := fun y => Gs (Φ (u y))
      L := fun y => Ls (Φ (u y))
      G_coeff := isCoeff_addP hZ hd (h.coeff 𝒜 sG)
      L_coeff := isCoeff_addP hZ hd (h.coeff 𝒜 sL)
      inv := fun y _ v => by
        change e₀ (L (Φ (u y)) (G (Φ (u y)) (e₀.symm v))) = v
        rw [g1, g2, e₀.apply_symm_apply]
      proj := fun y _ v => by
        change G (Φ (u y)) (e₀.symm (e₀ (L (Φ (u y)) v))) = 𝒜.aP (Φ (u y)) v
        rw [e₀.symm_apply_apply, g1, g3]
      cplx := fun y _ v => by
        change 𝒜.aK (Φ (u y)) (G (Φ (u y)) (e₀.symm v)) = G (Φ (u y)) (e₀.symm (Complex.I • v))
        rw [g1, hf.aK_cfG 𝒜, he₀']
      lim_G := fun x hx hΓ => by
        obtain ⟨φ, hφ, h2⟩ := h.lim_node 𝒜 (node_addP hZ hd hx hΓ).1 (node_addP hZ hd hx hΓ).2
        exact ⟨φ, hφ, fun k m _ => h2 sG k m⟩
      lim_L := fun x hx hΓ => by
        obtain ⟨φ, hφ, h2⟩ := h.lim_node 𝒜 (node_addP hZ hd hx hΓ).1 (node_addP hZ hd hx hΓ).2
        exact ⟨φ, hφ, fun k m _ => h2 sL k m⟩
      pair_G := fun x y hxy => by rw [h.pair x y hxy]
      pair_L := fun x y hxy => by rw [h.pair x y hxy]
      e := fun _ => e₀
      e_cplx := fun x v => by
        change e₀ ((Θ x).J₀.J v) = _
        rw [(hΘ x).J_eq]; exact he₀ v
      β := fun x => UnitaryLoop.one (Θ x).J₀
      smooth_β := fun _ => UnitaryLoop.isSmooth_one
      lim := fun x k m => ((hasy x).cls k m).congr (s₁ := 0) fun p _ => congrArg₂ (· - ·) (ContinuousLinearMap.ext fun v =>
        (congrArg (fun z => (Θ x).Λ' (X.polar (Θ x).φ p) (G (Φ (u (X.polar (Θ x).φ p))) z)) (e₀.symm_apply_apply v)).symm) rfl }
  have h0 : ∀ x, maslov (spLoop (𝒢.β x)) = 0 := fun x => UnitaryLoop.maslov_one
  rw [𝒪.c1_eq_frames h hZ hd hc hΘ 𝒢, GlobalFrame.chern, Finset.sum_congr rfl fun x _ => h0 x, Finset.sum_const_zero, neg_zero]

end OrbitData

/-! ## 3. The number of the index formula -/

namespace Building

variable [CompactSpace Q] {δ : WeightSequence J}

omit hf in
/-- **The number of the index formula for trivializations given by a global frame of `ξ` in which all orbits have the index `0`**: `(n - 3)(E - #Γ₊ - #Γ₋) + 2 r`, for every building of all classes, with several floors, nodes and components of arbitrary genus. -/
theorem hasIndexNumber_of_contactFrame (hf : ∀ (N : ℕ) (Φ : Q → Fin N → ℝ), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin N → ℝ) ∞ Φ → IsContactFrame J Φ f)
    (hψ : ∀ P : orbits H, ∃ (γ : EmbeddedLoop E Q) (ψ : SpecialCoord J (stdCS (n - 1))), γ ∈ P.1.reps ∧ ψ.loop = γ.1 ∧ (∀ (s : ℝ) v, ψ.D (s, 0) (0, v) = f (ψ.loop (s : S¹)) v) ∧
      ∀ (hP : IsReebOrbit H P.1) (hF : ψ.IsFor P.1) (hn : P.1.IsNondegenerate H), orbitIndex hP hF hn = 0)
    {α : Building H 3 (δ.δ 0).δ} [Nonempty α.dom.S] (hl : ∀ m, α.IsLevel δ m) :
    α.HasIndexNumber hl (((n : ℤ) - 3) * (α.dom.nodalEuler univ - α.data.pos.ncard - α.data.neg.ncard) + 2 * α.data.mark.ncard) := by
  choose γ ψ h1 h2 h3 h4 using hψ
  obtain ⟨N, Φ, ⟨𝒜⟩⟩ := exists_ambient_some J
  obtain ⟨𝒪, h𝒪⟩ := Building.exists_hasTriv hl fun P => ⟨h1 P, h2 P⟩
  refine ⟨γ, ψ, 𝒪, N, Φ, 𝒜, fun P => ⟨h1 P, h2 P⟩, h𝒪, ?_⟩
  have hO : ∀ x : (α.ends δ).Γ, ∃ P, α.data.orbit x.1 = some P := fun x => by
    refine α.isBuilding.exists_orbit ?_
    exact x.2
  have hc : 𝒪.c1 𝒜 (isSmoothCylMap hl) = 0 := 𝒪.c1_eq_zero 𝒜 (hf N Φ 𝒜.emb.contMDiff) _ fun x => by
    obtain ⟨P, hP⟩ := hO x
    rw [(h𝒪 x P hP).2]; exact h3 P
  have hm : ∀ x, muF 𝒪 x = 0 := fun x => by
    unfold muF
    split_ifs with hx
    · obtain ⟨P, hP⟩ := hO ⟨x, hx⟩
      obtain ⟨e1, e2⟩ := h𝒪 _ P hP
      have key : ∀ (P' : PeriodicOrbit E Q) (ψ' : SpecialCoord J (stdCS (n - 1))), P' = P.1 → ψ' = ψ P → ∀ (hP : IsReebOrbit H P') (hF : ψ'.IsFor P') (hn : P'.IsNondegenerate H), orbitIndex hP hF hn = 0 := by
        rintro _ _ rfl rfl; exact h4 P
      exact key _ _ e1 e2 _ _ _
    · rfl
  rw [indNum, hc, _root_.finsum_mem_congr rfl fun x _ => hm x, _root_.finsum_mem_congr rfl fun x _ => hm x, _root_.finsum_mem_zero, _root_.finsum_mem_zero]
  ring

end Building

end SFT
