import SFT.Building.StraightenCut
import SFT.Building.TransitionPunctures

/-!
# The straightening at the free punctures of a building

Source: Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 8, 10 and 11.2, and Definition 16.4; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.6.

At a free puncture `x` with the coordinate `z_x` let `h_x = Γ((τ, v'), z_x)` be a coordinate which depends on the parameters.

* `freeVal`: the map `u_z` in the coordinate `h_x`, with values in `ℝ × Q`; `freeVal_center`, `scAt_freeVal`.
* **`exists_freeEnd`**: for large `L` the straightened end is sc-smooth in `(τ, p)`, in the fixed coordinate `z_x`, with sc-smooth constants and remainder: the statement of `exists_cutEnd` at a free puncture.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open GWMemoir.Neck (IsCutoff)

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface BuildingFamily

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {I : Type} [Fintype I] {Y : I → NodalSurface 0}
  {B : BuildingData H (NodedSurface.sigma Y)} {N : ℕ} {δ : WeightSequence J} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P F₀ : Set (NodedSurface.sigma Y).S}
  {𝓕 : BuildingFamily B P F₀} {L : BaseLoops B N} {β : ℝ → ℝ} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ] {c : I} {OΛ : Set (Λ × (𝓕.T.F c).𝔡.E)}
  {D : NodalDiscs (Y c) (Λ × (𝓕.T.F c).𝔡.E) OΛ} {τ₀ : Λ} (S : VaryGluing (𝓕.T.F c) D τ₀) {v₀ : (ZSp δ hB N) 0} {C : StdChoice E Q} {Θ : RN N → RN C.N}

variable (L β C Θ) in
/-- **The map near a free puncture in the coordinate `h_x`**, with values in `ℝ × Q`; `φ` is the coordinate `z_x`. -/
def freeVal (i : Fin (B.top + 1)) (φ : OpenPartialHomeomorph (Y c).S ℂ) (Γ' : DiscFamily (Λ × (𝓕.T.F c).𝔡.E) OΛ) (z : Λ × (𝓕.PSp N hB) 0) (ζ : ℂ) : ℝ × Q :=
  ((splitVal L β S i z (φ.symm (Γ'.G ((z.1, S.v (splitPar 𝓕 c z)), ζ)))).1, C.ret (Θ (splitVal L β S i z (φ.symm (Γ'.G ((z.1, S.v (splitPar 𝓕 c z)), ζ)))).2))

/-- The points of the closed disc of a free puncture, off the puncture. -/
theorem freePt (𝓕 : BuildingFamily B P F₀) (hB : B.IsBuilding 3 (δ.δ 0).δ) {x : (Y c).S} (hz : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos) {q : ℝ × ℝ} (hq : 0 ≤ q.1) :
    expPolar q ∈ (pieceChart c (𝓕.𝔅.free _ hz)).target ∧ (⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (expPolar q)⟩ : (NodedSurface.sigma Y).S) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart ⟨c, x⟩) q ∧
      (⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (expPolar q)⟩ : (NodedSurface.sigma Y).S) ∉ B.punct ∪ (NodedSurface.sigma Y).nodalPts ∧ flo hB ⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (expPolar q)⟩ = flo hB ⟨c, x⟩ := by
  obtain ⟨h1, h2⟩ := pieceChart_free_symm 𝓕.𝔅 hz (expPolar_mem_ball hq)
  have h3 : (⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (expPolar q)⟩ : (NodedSurface.sigma Y).S) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart ⟨c, x⟩) q := by rw [h2, chart_free hz]; rfl
  refine ⟨h1, h3, ?_, Fin.ext (by rw [h3]; exact floor_polar 𝓕.𝔅 hB (.inr (.inr ⟨_, hz⟩)) hq)⟩
  rintro (h | h)
  · rw [h3] at h; exact polar_notMem_punct 𝓕.𝔅 (.inr (.inr ⟨_, hz⟩)) hq h
  · have h4 := mem_nodalPts_sigma.1 h
    exact 𝓕.free_notMem_union hz ⟨_, expPolar_mem_ball hq, h2.symm⟩ (mem_union.2 ⟨⟨_, h4⟩, self_mem_cdisk ⟨_, h4⟩ zero_le_one⟩)

/-- The coordinate `Γ'(w, ζ)` in polar form. -/
theorem _root_.SFT.DiscFamily.exists_polar {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {O : Set W} (Γ : DiscFamily W O) {w : W} (hw : w ∈ O) {ζ : ℂ} (hζ : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) : ∃ q : ℝ × ℝ, 0 ≤ q.1 ∧ expPolar q = Γ.G (w, ζ) := by
  obtain ⟨q, hq⟩ := General.exists_expPolar (Γ.ne_zero w hw ζ hζ)
  have h := Γ.norm_le_one hw hζ1
  rw [← hq, General.norm_expPolar', Real.exp_le_one_iff] at h
  exact ⟨q, by nlinarith [Real.pi_pos], hq⟩

variable {x : (Y c).S} (hz : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.neg ∪ B.pos) {Γ Γ' : DiscFamily (Λ × (𝓕.T.F c).𝔡.E) OΛ}

/-- **The values at the centre**: `(a, u)` of the building at the point with the coordinate `h_x = ζ`. -/
theorem freeVal_center (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) {ζ : ℂ} (hζ : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) :
    Θ (splitVal L β S (flo hB ⟨c, x⟩) (τ₀, 𝓕.pZero N hB v₀) ((pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ)))).2 = C.emb (B.u ⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (τ₀, 0)), ζ))⟩) ∧
    freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' (τ₀, 𝓕.pZero N hB v₀) ζ =
      (B.a ⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (τ₀, 0)), ζ))⟩, B.u ⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (τ₀, 0)), ζ))⟩) := by
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  have hw := (parO_center_mem S).1
  obtain ⟨q, hq, hqe⟩ := Γ'.exists_polar hw hζ hζ1
  obtain ⟨-, -, h1, h1'⟩ := freePt 𝓕 hB hz hq
  rw [hqe] at h1 h1'
  have h2 := (splitVal_center (L := L) S hβ h1 h1'.symm).trans (h₀.1 _ fun h => h1 (Or.inl h))
  have h3 : Θ (splitVal L β S (flo hB ⟨c, x⟩) (τ₀, 𝓕.pZero N hB v₀) ((pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀))), ζ)))).2 = C.emb (B.u ⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (τ₀, 0)), ζ))⟩) := by
    rw [e0, h2, hΘ]
  refine ⟨h3, Prod.ext ?_ ?_⟩
  · change (splitVal L β S _ _ _).1 = _
    rw [e0, h2]
  · change C.ret _ = _
    rw [h3, C.ret_emb]

/-- **The maps `freeVal` are sc-smooth** near all `ζ ≠ 0` of the closed disc. -/
theorem scAt_freeVal {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : IsOpen OΛ)
    {O : Set (Λ × (𝓕.PSp N hB) 0)} (hO : IsOpen O) (hO₀ : (τ₀, 𝓕.pZero N hB v₀) ∈ O)
    (hθ : IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const (Λ × (𝓕.T.F c).𝔡.E)) O fun z => (z.1, S.v (splitPar 𝓕 c z))) {ζ : ℂ} (hζ : ζ ≠ 0) (hζ1 : ‖ζ‖ ≤ 1) :
    ScAt (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z ζ => (((freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z ζ).1, C.emb (freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z ζ).2) : Tgt C.N)) (τ₀, 𝓕.pZero N hB v₀) ζ := by
  have e0 : splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) := Prod.ext rfl (𝓕.famPar_zero v₀ c)
  have hw := (parO_center_mem S).1
  obtain ⟨q, hq, hqe⟩ := Γ'.exists_polar hw hζ hζ1
  obtain ⟨ht, -, h1, h1'⟩ := freePt 𝓕 hB hz hq
  rw [hqe] at ht h1 h1'
  have k1 := surfScAt_splitVal (L := L) (w := w) (w0 := w0) (wmono := wmono) S (j := id) (q₀ := (pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (τ₀, 0)), ζ))) hβ (center_glueReg v₀) (center_famPar v₀) (𝓕.famPar_zero v₀ c)
    (Eventually.of_forall fun _ => contMDiffAt_id) (by have h7 := mfderiv_id (I := 𝓘(ℝ, E2)) (x := (pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (τ₀, 0)), ζ))); exact h7 ▸ injective_id) h1 h1'.symm
  have k2 := scAt_symm (X := 𝓕.TSp Λ N hB) (pieceChart_isHolChart (𝓕.𝔅.free_hol _ hz)) ht k1
  have k3 := k2.comp (P := Λ × (𝓕.T.F c).𝔡.E) hO hO₀ hθ (z₀ := ζ) (G := Γ'.G) (by
    rw [e0]
    exact (continuousAt_fst (p := ((τ₀, S.v (τ₀, 0)), ζ))).eventually (hOΛ.mem_nhds hw) |>.mono fun y hy => Γ'.smooth _ hy _) (by rw [e0]) (by rw [e0]; exact Γ'.imm _ hw ζ)
  have hΦ : ∀ y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N, Θ y.2.2 ∈ C.tube → ContDiffAt ℝ ∞ (fun y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N => ((y.2.1, C.emb (C.ret (Θ y.2.2))) : Tgt C.N)) y := fun y hy => by
    have a1 : ContDiffAt ℝ ∞ (fun u => C.emb (C.ret u)) (Θ y.2.2) := contMDiffAt_iff_contDiffAt.1 (C.isEmb.contMDiff.contMDiffAt.comp _ ((C.contMDiffOn_ret _ hy).contMDiffAt (C.isOpen_tube.mem_nhds hy)))
    exact (contDiffAt_fst.comp y contDiffAt_snd).prodMk (ContDiffAt.comp (g := fun u => C.emb (C.ret u)) (f := fun y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N => Θ y.2.2) y a1 (hΘs.contDiffAt.comp y (contDiffAt_snd.comp y contDiffAt_snd)))
  refine (k3.smooth hO hO₀ hθ (Φ := fun y => ((y.2.1, C.emb (C.ret (Θ y.2.2))) : Tgt C.N)) ?_)
  have c1 : Continuous fun y : ((Λ × (𝓕.T.F c).𝔡.E) × ℂ) × Tgt N => Θ y.2.2 := hΘs.continuous.comp (continuous_snd.comp continuous_snd)
  refine (c1.continuousAt.eventually (C.isOpen_tube.mem_nhds ?_)).mono hΦ
  have h5 := (freeVal_center (L := L) (C := C) (Θ := Θ) (Γ' := Γ') S hz hβ h₀ hΘ hζ hζ1).1
  exact (congrArg (· ∈ C.tube) h5).mpr (C.mem_tube _)

/-- **The straightened end at a free puncture** `x`, with the sign `ε` and the orbit `P`: for all large `ℓ` the maps `ρ_ℓ(u_z)`, straightened in the coordinate `h_x`, are sc-smooth in `z = (τ, p)` near the centre
and all points `ζ ≠ 0` of the closed disc, in the fixed coordinate `ζ`, and they are orbit cylinders plus a remainder in `H^{3,δ}`, with sc-smooth constants and remainder. -/
theorem exists_freeEnd [T2Space Q] {w : ℕ → ℝ} {w0 : 0 ≤ w 0} {wmono : StrictMono w} (hw2 : ∀ m, w m < 2 * Real.pi) (hβ : IsCutoff β) (h₀ : IsCenter 𝓕.𝔅 L v₀) (hΘs : ContDiff ℝ ∞ Θ) (hΘ : ∀ q, Θ (L.emb q) = C.emb q) (hOΛ : IsOpen OΛ) (hΓ : ∀ w ∈ OΛ, ∀ z, Γ.G (w, Γ'.G (w, z)) = z ∧ Γ'.G (w, Γ.G (w, z)) = z)
    {ε : ℤ} (hε : (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.posAll ∧ ε = 1 ∨ (⟨c, x⟩ : (NodedSurface.sigma Y).S) ∈ B.negAll ∧ ε = -1) {P₁ : orbits H} (hP : B.orbit ⟨c, x⟩ = some P₁) (G : StdLoop C P₁.1)
    {N' : ℕ} {e : Q → RN N'} (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, RN N') ∞ e) :
    ∀ᶠ ℓ : ℝ in atTop, ∃ O : Set (Λ × (𝓕.PSp N hB) 0), IsOpen O ∧ (τ₀, 𝓕.pZero N hB v₀) ∈ O ∧ (∀ z ∈ O, StrDom G ε ℓ fun p => freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z (expPolar p)) ∧
      (∀ ζ : ℂ, ζ ≠ 0 → ‖ζ‖ ≤ 1 → ScAt (X := 𝓕.TSp Λ N hB) w w0 wmono (fun z ζ => (((orbRhoZ G ε ℓ (freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z) (Γ.G ((z.1, S.v (splitPar 𝓕 c z)), ζ))).1,
        e (orbRhoZ G ε ℓ (freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z) (Γ.G ((z.1, S.v (splitPar 𝓕 c z)), ζ))).2) : Tgt N')) (τ₀, 𝓕.pZero N hB v₀) ζ) ∧
      ∃ (k m : Λ × (𝓕.PSp N hB) 0 → ℝ) (h : Λ × (𝓕.PSp N hB) 0 → (posSc N' w w0 wmono) 0), IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O k ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) (F := ScBanach.const ℝ) O m ∧ IsScSmooth (E := 𝓕.TSp Λ N hB) O h ∧
        ∀ z ∈ O, ∀ p : ℝ × ℝ, 0 ≤ p.1 → (((orbRhoZ G ε ℓ (freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z) (Γ.G ((z.1, S.v (splitPar 𝓕 c z)), expPolar p))).1,
          e (orbRhoZ G ε ℓ (freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z) (Γ.G ((z.1, S.v (splitPar 𝓕 c z)), expPolar p))).2) : Tgt N') =
            stdEnd (fun t => e (G.γ.1 (t : AddCircle (1 : ℝ)))) (ε * P₁.1.T) (ε * P₁.1.k) (k z) (m z) p + halfP (h z) (upP p) := by
  have hw := (parO_center_mem S).1
  obtain ⟨O, hO, hO₀, -, hθ⟩ := exists_isScSmooth_discPar S v₀
  have e0 : S.v (splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀)) = S.v (τ₀, 0) := by rw [show splitPar 𝓕 c (τ₀, 𝓕.pZero N hB v₀) = (τ₀, 0) from Prod.ext rfl (𝓕.famPar_zero v₀ c)]
  -- the building at the end
  set z₀ : (NodedSurface.sigma Y).S := ⟨c, x⟩ with hz₀
  have hE : (NodedSurface.sigma Y).HasEnd 3 ((δ.δ 0).δ (some P₁)) (ε : ℝ) P₁.1 B.a B.u z₀ := by
    rcases hε with ⟨h, rfl⟩ | ⟨h, rfl⟩
    · simpa using hB.end_pos z₀ h P₁ hP
    · simpa using hB.end_neg z₀ h P₁ hP
  have hεs : IsEndSign (ε : ℝ) := by rcases hε with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [IsEndSign]
  have hev := hB.eventually_punct z₀
  have ha : ∀ᶠ y in 𝓝[≠] z₀, ContinuousAt B.a y := hev.mono fun y hy => (hB.continuousAt hy.1).1
  have hu : ∀ᶠ y in 𝓝[≠] z₀, ContinuousAt B.u y := hev.mono fun y hy => (hB.continuousAt hy.1).2
  obtain ⟨ψ, hψ, hψ1, -⟩ := exists_familyDiscChart (𝓕.𝔅.chart_hol z₀) (Γ := Γ) (Γ' := Γ') hw (fun z => (hΓ _ hw z).1) (fun z => (hΓ _ hw z).2)
  obtain ⟨cc, γ, hγ, hrep⟩ := hE.read hεs (by norm_num) ((δ.δ 0).pos _).le ((δ.δ 0).lt _) ha hu hψ
  obtain ⟨m₀, hm₀⟩ := hrep.eventually_strDom G le_rfl hψ ha hu hγ
  have hpol : ∀ p : ℝ × ℝ, 0 ≤ p.1 → (B.a ((NodedSurface.sigma Y).polar ψ p), B.u ((NodedSurface.sigma Y).polar ψ p)) = freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' (τ₀, 𝓕.pZero N hB v₀) (expPolar p) := fun p hp => by
    have h1 : (NodedSurface.sigma Y).polar ψ p = ⟨c, (pieceChart c (𝓕.𝔅.free _ hz)).symm (Γ'.G ((τ₀, S.v (τ₀, 0)), expPolar p))⟩ := by
      obtain ⟨q, hq, hqe⟩ := Γ'.exists_polar hw (expPolar_ne_zero' p) (norm_expPolar_le hp)
      rw [NodedSurface.polar, hψ1, ← hqe]
      exact (freePt 𝓕 hB hz hq).2.1.symm
    rw [h1, (freeVal_center (L := L) (C := C) (Θ := Θ) (Γ' := Γ') S hz hβ h₀ hΘ (expPolar_ne_zero' p) (norm_expPolar_le hp)).2]
  filter_upwards [hm₀ 1 one_pos, eventually_ge_atTop 26] with ℓ a1 hℓ
  obtain ⟨b1, -, -, b4⟩ := a1
  obtain ⟨s1, s2, s3⟩ := slice_congr (G := G) (ε := ε) (L := ℓ) (w := fun p => (B.a ((NodedSurface.sigma Y).polar ψ p), B.u ((NodedSurface.sigma Y).polar ψ p)))
    (w' := fun p => freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' (τ₀, 𝓕.pZero N hB v₀) (expPolar p)) fun t => hpol (ℓ, t) (by simp only; linarith)
  obtain ⟨O₁, hO₁, hx₁, hs, d1, d2, k, m, h, hk, hm, hh, key⟩ := exists_straightEnd (X := 𝓕.TSp Λ N hB) (h0 := w0) (hmono := wmono) hw2 G ε hℓ (v := fun z => freeVal L β S C Θ (flo hB ⟨c, x⟩) (pieceChart c (𝓕.𝔅.free _ hz)) Γ' z) (x₀ := (τ₀, 𝓕.pZero N hB v₀))
    (fun ζ h1 h2 => scAt_freeVal S hz hβ h₀ hΘs hΘ hOΛ hO hO₀ hθ (norm_pos_iff.1 ((Real.exp_pos _).trans_le h1)) h2) hO hO₀ (s3 b1) (fun p h1 h2 => by
      have h3 := (b4 p h1 h2).1
      have h4 := hpol p (by linarith)
      simp only [joinVal, endCyl, s1, s2] at h3
      have h5 := congrArg Prod.snd h4
      simp only at h5
      rw [h5] at h3
      exact h3) Γ hOΛ hθ (by simp only [e0]; exact hw) he
  exact ⟨O₁, hO₁, hx₁, d1, d2, k, m, h, hk, hm, hh, key⟩

end SFT
