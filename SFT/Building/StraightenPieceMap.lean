import SFT.Building.StraightenAssembly
import SFT.Building.StraightenNode
import SFT.Building.StraightenFree
import SFT.Building.RestrictMaps
import SFT.Perturbation.DiscFieldChart

/-!
# The map of a piece, straightened at all its free punctures

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 12 and 13, and Section 17.

`B` is a building with a uniformizing family `𝓕` of its domain, `C` a building without interface pairs which lies in `B` by an embedding `e`, for example a piece of a floor. At all nodal points and at the free punctures of `B` there are coordinates `h_x(w, z)`, `w = (τ, v')`.

* `sumVal`: the glued maps `u_z`, `z = (τ, p)`, on the surface of `B`; `surfScAt_sumVal`.
* `strVal`: the maps `ρ_ℓ(u_z)`, straightened at the depth `ℓ` in the coordinate `h_x`, at the punctures of `B`; `exists_endData`: their constants and remainders are sc-smooth; `strVal_eq`: they are `u_z` for small `s`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff glLength glTwist)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {OΛ : ∀ c, Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)} {τ₀ : Λ}

/-! ## 1. The glued maps -/

variable (L β) in
/-- **The glued maps `u_z`** on the surface of `B`, on the piece `Y_c` in the motion `ϑ_y`, `y = (τ, (a, v))` the parameter of `z = (τ, p)` at `Y_c`; near the nodes in `A` they are functions on the glued surface. -/
def sumVal (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) (A : ∀ c, Set (Y c).nodes) (z : Λ × (𝓕.PSp N hB) 0) (y : (NodedSurface.sigma Y).S) : Tgt N := partVal L β (S y.1) (A y.1) (flo hB y) z y.2

variable (S : ∀ c, VaryGluing (𝓕.T.F c) (D c) τ₀) {A : ∀ c, Set (Y c).nodes} {p₀ : (𝓕.PSp N hB) 0}

/-- **They are sc-smooth**, also after the composition with an embedding of another surface. -/
theorem surfScAt_sumVal {I' : Type} [Finite I'] {Y' : I' → NodalSurface 0} {e : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S} (he : NodedSurface.IsEmb (X := NodedSurface.sigma Y) (Y := NodedSurface.sigma Y') e)
    (hA : ∀ c, ∀ x : nodalPts (Y c), nodeOf x ∈ A c → ∀ w ∈ OΛ c, ∀ z, ((D c).Γ x).G (w, z) = z) (hβ : IsCutoff β) (hp : GlueReg p₀.1) (hO : ∀ c, 𝓕.famPar p₀ c ∈ (𝓕.T.F c).O) (h0 : ∀ c, 𝓕.famPar p₀ c = 0)
    {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} {y : (NodedSurface.sigma Y').S} (hn : e y ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts) :
    SurfScAt (A := E2) (E := Tgt N) (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z y => sumVal L β S A z (e y)) (τ₀, p₀) y := by
  obtain ⟨c, q, hq⟩ : ∃ c, ∃ q : (Y c).S, e y = ⟨c, q⟩ := ⟨_, _, rfl⟩
  have h1 := surfScAt_partVal (L := L) (w := w) (w0 := w0) (wmono := wmono) (S c) (hA c) hβ hp hO (h0 c) (q₀ := q) (by rw [← hq]; exact hn) rfl
  have he' : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ e := he.smooth
  have hr : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (pieceRetr Y c) := contMDiff_pieceRetr c
  have hret : pieceRetr Y c (e y) = q := by rw [hq, pieceRetr_mk]
  obtain ⟨g, g1, g2⟩ := he.inv y
  have hmk : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E2) ∞ (fun y : (Y c).S => (⟨c, y⟩ : (NodedSurface.sigma Y).S)) := contMDiff_sigmaMk (M := fun c => (Y c).S) (J₀ := 𝓘(ℝ, E2)) c
  have hopen : ∀ᶠ y' in 𝓝 y, ∃ q', e y' = ⟨c, q'⟩ := by
    have h2 : IsOpen (range (pieceMk (Y := Y) c)) := (isOpenEmbedding_pieceMk (Y := Y) c).isOpen_range
    filter_upwards [he.smooth.continuous.continuousAt.eventually (h2.mem_nhds ⟨q, hq.symm⟩)] with y' ⟨q', h3⟩ using ⟨q', h3.symm⟩
  have h3 : SurfScAt (A := E2) (E := Tgt N) (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z y => partVal L β (S c) (A c) (flo hB ⟨c, q⟩) z (pieceRetr Y c (e y))) (τ₀, p₀) y := by
    refine SurfScAt.comp (A₁ := E2) h1 isOpen_univ (mem_univ _) (θ := fun _ => (0 : ℝ)) (isScSmooth_const_val (isScDomain_univ _) (0 : ℝ)) (G := fun y : ℝ × (NodedSurface.sigma Y').S => pieceRetr Y c (e y.2)) (Φ := fun y => y.2)
      (Eventually.of_forall fun y => ContMDiffAt.comp y (hr.comp he').contMDiffAt contMDiffAt_snd) hret ?_ (Eventually.of_forall fun _ => contMDiffAt_snd)
    refine injective_mfderiv_of_leftInverse (g := fun y' => pieceRetr Y c (e y')) (σ := fun q' => g ⟨c, q'⟩) ((hr.comp he').contMDiffAt.mdifferentiableAt (by simp)) ?_ ?_
    · refine ContMDiffAt.mdifferentiableAt (n := ∞) (ContMDiffAt.comp (g := g) _ ?_ hmk.contMDiffAt) (by simp)
      simp only [hret, ← hq]; exact g2
    · filter_upwards [hopen] with y' ⟨q', h4⟩
      rw [h4, pieceRetr_mk, ← h4, g1]
  refine h3.congr ?_
  have hfl : ∀ᶠ y' in 𝓝 y, flo hB (e y') = flo hB (e y) :=
    (he.smooth.continuous.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq _).1 hB.floor_const (e y))).mono fun y' h => Fin.ext h
  filter_upwards [(continuous_snd.tendsto ((τ₀, p₀), y)).eventually (hopen.and hfl)] with y' ⟨⟨q', h4⟩, h5⟩
  rw [sumVal, h5, hq, h4, pieceRetr_mk]

/-! ## 2. The ends -/

/-- The sign of a puncture, also at an interface. -/
def endSgn (B : BuildingData H (NodedSurface.sigma Y)) (y : (NodedSurface.sigma Y).S) : ℤ := by classical exact if y ∈ B.posAll then 1 else -1

/-- `ρ_ℓ` for an orbit or no orbit, as a function of `ζ = e^{-2π(s + it)}`. -/
def rhoZ {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) (o : OrbitsStar H) (ε : ℤ) (ℓ : ℝ) (v : ℂ → ℝ × Q) (ζ : ℂ) : ℝ × Q :=
  match o with
  | none => v ζ
  | some P => orbRhoZ (G P) ε ℓ v ζ

variable {C : StdChoice E Q} (G : ∀ P : orbits H, StdLoop C P.1) (Θ : RN N → RN C.N) (Γf Γf' : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c))

/-- `(a, L.emb u)`. -/
def BaseLoops.tgt (L : BaseLoops B N) (v : ℝ × Q) : Tgt N := (v.1, L.emb v.2)

variable (L β) in
open Classical in
/-- **The map `ρ_ℓ(u_z)` at the puncture `y`**, straightened at the depth `ℓ` in the coordinate `h_y`, as a function of the coordinate `ζ` of the family. -/
def strVal (ℓ : ℝ) (z : Λ × (𝓕.PSp N hB) 0) : (NodedSurface.sigma Y).S → ℂ → Tgt N
  | ⟨c, x⟩, ζ =>
    if h : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos then
      L.tgt (rhoZ G (B.orbit ⟨c, x⟩) (endSgn B ⟨c, x⟩) ℓ (freeVal L β (S c) C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ h)) (Γf' c x) z) ((Γf c x).G ((z.1, (S c).v (splitPar 𝓕 c z)), ζ)))
    else if h : x ∈ nodalPts (Y c) then
      L.tgt (rhoZ G (B.orbit ⟨c, x⟩) (endSgn B ⟨c, x⟩) ℓ (cutVal L β (S c) C Θ (flo hB ⟨c, x⟩) ⟨x, h⟩ z) (((D c).Γ ⟨x, h⟩).G ((z.1, (S c).v (splitPar 𝓕 c z)), ζ)))
    else 0

variable {v₀ : (ZSp δ hB N) 0}

/-- **The constants and the remainder of the straightened ends are sc-smooth** near `(τ₀, centre)`, for all large `ℓ`, at every puncture `y` of `B`: at the free ones and at those of the interfaces. -/
theorem exists_endData [T2Space Q] {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} (hw2 : ∀ m, w m < 2 * Real.pi) (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : ∀ c, IsOpen (OΛ c))
    (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {y : (NodedSurface.sigma Y).S} (hy : y ∈ B.punct) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧
      ∃ (k m : Λ × (𝓕.PSp N hB) 0 → ℝ) (h : Λ × (𝓕.PSp N hB) 0 → (posSc N w w0 wmono) 0), IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O k ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O m ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) O h ∧
        ∀ z ∈ O, ∀ p : ℝ × ℝ, 0 ≤ p.1 → strVal L β S G Θ Γf Γf' ℓ z y (expPolar p) = stdEnd (loopR (L.emb ∘ L.γ y)) (endSgn B y * perOf B y) (endSgn B y * covOf B y) (k z) (m z) p + halfP (h z) (upP p) := by
  classical
  obtain ⟨P₁, hP⟩ := hB.exists_orbit hy
  obtain ⟨c, x⟩ := y
  have hε : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll ∧ endSgn B ⟨c, x⟩ = 1 ∨ (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.negAll ∧ endSgn B ⟨c, x⟩ = -1 := by
    by_cases h : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll
    · exact Or.inl ⟨h, if_pos h⟩
    · exact Or.inr ⟨hy.resolve_left h, if_neg h⟩
  have hT : perOf B ⟨c, x⟩ = P₁.1.T := by simp only [perOf, hP]; rfl
  have hk : covOf B ⟨c, x⟩ = P₁.1.k := by simp only [covOf, hP]; rfl
  -- the two parametrizations of the orbit
  obtain ⟨γ', hγ', hγ⟩ := L.mem _ _ hP
  obtain ⟨θ, hθ⟩ := exists_loopRot hγ' (G P₁).mem
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  have std : ∀ (τ : ℝ) (κ : ℤ) (a b : ℝ) (p : ℝ × ℝ), stdEnd (fun t => L.emb ((G P₁).γ.1 (t : AddCircle (1 : ℝ)))) τ κ a b p = stdEnd (loopR (L.emb ∘ L.γ ⟨c, x⟩)) τ κ a (b + θ) p := fun τ κ a b p => by
    refine Prod.ext rfl (congrArg L.emb ?_)
    rw [hθ, loopRot_apply, hγ]
    exact congrArg γ'.1 (by rw [← add_assoc, AddCircle.coe_add]; rfl)
  by_cases h : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos
  · filter_upwards [exists_freeEnd (w0 := w0) (wmono := wmono) (S c) h (Γ := Γf c x) (Γ' := Γf' c x) hw2 hβ h₀ hΘs hΘ (hOΛ c) (hΓ c x) hε hP (G P₁) L.smooth] with ℓ ⟨O, hO, hO₀, _, _, k, m, r, hks, hms, hr, key⟩
    refine ⟨O, hO, hO₀, k, fun z => m z + θ, r, hks, isScSmooth_contDiff_comp (isScDomain_open (X := 𝓕.TSp Λ N hB) hO) hms (g := fun q : ℝ => q + θ) (by fun_prop), hr, fun z hz p hp => ?_⟩
    rw [strVal, dif_pos h, hP, hT, hk, ← std]
    exact key z hz p hp
  · have hx : x ∈ nodalPts (Y c) := by
      rcases hy with (h1 | ⟨z', h1⟩) | (h1 | ⟨z', h1⟩)
      exacts [absurd (Or.inr h1) h, mem_nodalPts_sigma.1 h1.mem_nodalPts.1, absurd (Or.inl h1) h, mem_nodalPts_sigma.1 h1.mem_nodalPts.2]
    filter_upwards [exists_cutEnd (w0 := w0) (wmono := wmono) (S c) hw2 hβ h₀ hΘs hΘ (hOΛ c) ⟨x, hx⟩ hε hP (G P₁) L.smooth] with ℓ ⟨O, hO, hO₀, _, _, k, m, r, hks, hms, hr, key⟩
    refine ⟨O, hO, hO₀, k, fun z => m z + θ, r, hks, isScSmooth_contDiff_comp (isScDomain_open (X := 𝓕.TSp Λ N hB) hO) hms (g := fun q : ℝ => q + θ) (by fun_prop), hr, fun z hz p hp => ?_⟩
    rw [strVal, dif_neg h, dif_pos hx, hP, hT, hk, ← std]
    exact key z hz p hp

open Classical in
/-- **The coordinate `h_y(w, ζ)`** at a puncture `y = ⟨c, x⟩` of `B`. -/
def endCoord (D : ∀ c, NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)) (Γf : ∀ c, (Y c).S → DiscFamily (Λ × (𝓕.T.F c).𝔡.E) (OΛ c)) (c : I) (x : (Y c).S) (w : Λ × (𝓕.T.F c).𝔡.E) (ζ : ℂ) : ℂ :=
  if (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos then (Γf c x).G (w, ζ) else if h : x ∈ nodalPts (Y c) then ((D c).Γ ⟨x, h⟩).G (w, ζ) else ζ

theorem rhoZ_of_le (o : OrbitsStar H) (ε : ℤ) {ℓ : ℝ} (v : ℂ → ℝ × Q) {ζ : ℂ} (h : Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ‖ζ‖) : rhoZ G o ε ℓ v ζ = v ζ := by
  match o with
  | none => rfl
  | some P₁ =>
    obtain ⟨p, rfl⟩ := General.exists_expPolar (norm_pos_iff.1 ((Real.exp_pos _).trans_le h))
    rw [General.norm_expPolar', Real.exp_le_exp] at h
    exact (orbRhoZ_expPolar _ _ _ _ _).trans (orbRho_of_le (by nlinarith [Real.pi_pos]))

/-- **For small `s` the straightened map is `u_z`**, followed by the retraction to `Q`. -/
theorem strVal_eq (hB : B.IsBuilding 3 (δ.δ 0).δ) (hΓ : ∀ c x, ∀ w ∈ OΛ c, ∀ z, (Γf c x).G (w, (Γf' c x).G (w, z)) = z ∧ (Γf' c x).G (w, (Γf c x).G (w, z)) = z) {ℓ : ℝ} {z : Λ × (𝓕.PSp N hB) 0} {c : I} {x : (Y c).S}
    (hy : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.punct) (hw : (z.1, (S c).v (splitPar 𝓕 c z)) ∈ OΛ c) {p : ℝ × ℝ} (hp : 0 ≤ p.1)
    (h : Real.exp (-2 * Real.pi * (ℓ + 1)) ≤ ‖endCoord D Γf c x (z.1, (S c).v (splitPar 𝓕 c z)) (expPolar p)‖) {q : (Y c).S} (hq : (⟨c, q⟩ : (NodedSurface.sigma Y).S) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart ⟨c, x⟩) p) :
    strVal L β S G Θ Γf Γf' ℓ z ⟨c, x⟩ (expPolar p) = L.tgt ((splitVal L β (S c) (flo hB ⟨c, x⟩) z q).1, C.ret (Θ (splitVal L β (S c) (flo hB ⟨c, x⟩) z q).2)) := by
  classical
  by_cases h1 : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos
  · rw [endCoord, if_pos h1] at h
    have h2 : (pieceChart c (𝓕.𝔅.free _ h1)).symm (expPolar p) = q := eq_of_heq (Sigma.mk.inj ((freePt 𝓕 hB h1 hp).2.1.trans hq.symm)).2
    rw [strVal, dif_pos h1, rhoZ_of_le G _ _ _ h, freeVal, (hΓ c x _ hw _).2, h2]
  · have hx : x ∈ nodalPts (Y c) := by
      rcases hy with (h2 | ⟨z', h2⟩) | (h2 | ⟨z', h2⟩)
      exacts [absurd (Or.inr h2) h1, mem_nodalPts_sigma.1 h2.mem_nodalPts.1, absurd (Or.inl h2) h1, mem_nodalPts_sigma.1 h2.mem_nodalPts.2]
    rw [endCoord, if_neg h1, dif_pos hx] at h
    have hd : 𝓕.𝔅.𝒟 c = (𝓕.T.F c).𝒟 := 𝓕.discs c
    have h2 : (𝓕.T.F c).𝒟.pt ⟨x, hx⟩ (expPolar p) = q := by
      have h3 := polar_chart 𝓕.𝔅 ⟨x, hx⟩ p hB
      rw [hd] at h3
      exact eq_of_heq (Sigma.mk.inj (h3.symm.trans hq.symm)).2
    rw [strVal, dif_neg h1, dif_pos hx, rhoZ_of_le G _ _ _ h, cutVal, (D c).left ⟨x, hx⟩ _ hw _]
    exact congrArg (fun q => L.tgt ((splitVal L β (S c) (flo hB ⟨c, x⟩) z q).1, C.ret (Θ (splitVal L β (S c) (flo hB ⟨c, x⟩) z q).2))) h2

end SFT
