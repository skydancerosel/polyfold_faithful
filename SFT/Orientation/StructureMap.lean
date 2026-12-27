import SFT.Orientation.StructureFamily
import SFT.Orientation.TwistStructure
import SFT.Orientation.MapOr

/-!
# The orientation of the linearized operator of a map along a family of complex structures

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8 (the orientations are continuous in the complex structure); Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §14.4 and §18.3.

`(a, u)` is a map asymptotic to periodic orbits, `κ_p` complex structures on the surface, equal to `j` on a neighbourhood `N` of the punctures and nodal points. `χ_p = ½ (1 - j κ_p)`.

* `Shifted.pullTerm`: the term `A ∘ χ` for `κ`; `Shifted.isZeroOrder_pullTerm`, `Shifted.hasFrame_pullTerm`.
* `OrbitData.withJ`: the data at the punctures for `κ`: the same coordinates, restricted to `N`.
* `Shifted.map`: the bundle of `(a, u)` for `j` and `κ`, with the term `A ∘ χ`.
* **`Shifted.tr_eq_mapOr`**: the orientation `mapOr` for `κ` is, up to the compact change of the term of order zero, the orientation obtained with the frames for `j`.
* `Shifted.cpt_floorSec`: this change is compact.
* **`isOrn_mapOr_withJ`**: the orientations `mapOr` for `κ_p`, on fixed spaces of sections and forms, are continuous in `p`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop)

noncomputable section

namespace SFT.Orientation

open NodedSurface EndSystem EndSystem.EndBundle

/-! ## 1. The term `A ∘ χ` -/

namespace Shifted

variable {X : NodedSurface} {W : EndSystem X} {κ : AlmostComplexStructure E2 X.S} {N : Set X.S} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {B : W.EndBundle F} {B' : (W.withJ κ).EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F}

/-- `A ∘ χ`. -/
def pullTerm (X : NodedSurface) (κ : AlmostComplexStructure E2 X.S) (A : X.S → F →L[ℝ] E2 →L[ℝ] F) (y : X.S) : F →L[ℝ] E2 →L[ℝ] F := ((ContinuousLinearMap.compL ℝ E2 E2 F).flip (shiftJ X.j κ y)) ∘L A y

theorem pullTerm_apply (y : X.S) (v : F) (w : E2) : pullTerm X κ A y v w = A y v (shiftJ X.j κ y w) := rfl

variable (a : Shifted κ N B B' A (pullTerm X κ A))
include a

theorem isZeroOrder_pullTerm (hA : B.IsZeroOrder A) : B'.IsZeroOrder (pullTerm X κ A) where
  anti y hy v w := by
    have h1 : A y v (shiftJ X.j κ y (κ.J y w)) = -B.K y (A y v (shiftJ X.j κ y w)) := (congrArg (A y v) (shiftJ_comp y w)).trans (hA.anti y hy _ _)
    refine (pullTerm_apply (X := X) (κ := κ) (A := A) y v (κ.J y w)).trans (h1.trans ?_)
    rw [a.K y hy]; rfl
  smooth y hy := by
    obtain ⟨φ, hφ, h1⟩ := hA.smooth y hy
    obtain ⟨ψ, hψ⟩ := (X.withJ κ).exists_isHolChart y
    refine ⟨ψ, hψ, ?_⟩
    have hpt : ∀ᶠ z in 𝓝 y, z ∉ W.pts := W.finite_pts.isClosed.isOpen_compl.mem_nhds hy
    filter_upwards [h1, (φ.open_source.mem_nhds hφ.1 : ∀ᶠ z in 𝓝 y, z ∈ φ.source), (ψ.open_source.mem_nhds hψ.1 : ∀ᶠ z in 𝓝 y, z ∈ ψ.source), hpt] with z hz hs hs' hzp
    have c := chiFactor_smooth (κ := κ) hφ hψ hs hs'
    have cr : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => (chiFactor κ φ ψ z).re) z := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun w : ℂ => w.re) z Complex.reCLM.contDiff.contMDiff.contMDiffAt c
    have ci : ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ (fun z => (chiFactor κ φ ψ z).im) z := ContMDiffAt.comp (I' := 𝓘(ℝ, ℂ)) (g := fun w : ℂ => w.im) z Complex.imCLM.contDiff.contMDiff.contMDiffAt c
    refine ((cr.smul hz).sub (ci.smul ((B.K_coeff.smooth z hzp).clm_comp hz))).congr_of_eventuallyEq ?_
    filter_upwards [φ.open_source.mem_nhds hs, ψ.open_source.mem_nhds hs', W.finite_pts.isClosed.isOpen_compl.mem_nhds hzp] with x hx hx' hxp
    refine ContinuousLinearMap.ext fun v => ?_
    have e1 : shiftJ X.j κ x (X.vec ψ x 1) = (chiFactor κ φ ψ x).re • X.vec φ x 1 + (chiFactor κ φ ψ x).im • X.j.J x (X.vec φ x 1) := by
      rw [shiftJ_vec hφ hψ hx hx' 1, hφ.J_vec hx, ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp [Complex.re_add_im]
    have e2 : A x v (shiftJ X.j κ x (X.vec ψ x 1)) = (chiFactor κ φ ψ x).re • A x v (X.vec φ x 1) - (chiFactor κ φ ψ x).im • B.K x (A x v (X.vec φ x 1)) := by
      rw [e1, map_add, map_smul, map_smul, hA.anti x hxp, smul_neg, sub_eq_add_neg]
    exact (pullTerm_apply (X := X) (κ := κ) (A := A) x v (X.vec ψ x 1)).trans e2
  bdd x hx := by
    obtain ⟨φ, hφ, h1, h2⟩ := hA.bdd x hx
    have hN : ∀ᶠ z in 𝓝 x, X.j.J z = κ.J z := by filter_upwards [a.isOpen.mem_nhds (a.sub hx)] with z hz using (a.eq z hz).symm
    obtain ⟨φ', h3, h4, h5⟩ := exists_restr_holChart (X := X) (κ₁ := X.j) (κ₂ := κ) (φ' := φ) (x := x) hφ hN
    obtain ⟨s, hs⟩ := hφ.exists_polar_nhds hN
    have e : ∀ p : ℝ × ℝ, s ≤ p.1 → ContinuousLinearMap.apply ℝ F (X.ds φ (X.polar φ p)) ∘L A (X.polar φ p) = ContinuousLinearMap.apply ℝ F ((X.withJ κ).ds φ' ((X.withJ κ).polar φ' p)) ∘L pullTerm X κ A ((X.withJ κ).polar φ' p) := fun p hp => by
      have e1 : (X.withJ κ).polar φ' p = X.polar φ p := congrFun h4 _
      have e2 : ∀ y : X.S, (X.withJ κ).ds φ' y = X.ds φ y := fun y => by
        have k : (X.withJ κ).vec φ' y = X.vec φ y := by
          have k1 : (X.withJ κ).vec φ' y = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) φ'.symm (φ' y) := rfl
          rw [k1, h4, h5]; rfl
        have k2 : (X.withJ κ).ds φ' y = (X.withJ κ).vec φ' y (-2 * Real.pi * φ' y) := rfl
        rw [k2, k, h5]; rfl
      refine ContinuousLinearMap.ext fun v => ?_
      have k3 : A (X.polar φ p) v (X.ds φ (X.polar φ p)) = pullTerm X κ A (X.polar φ p) v (X.ds φ (X.polar φ p)) := by
        rw [pullTerm_apply, shiftJ_eq_id (hs p hp).2.symm]
      refine Eq.trans k3 ?_
      have k4 : ∀ (y y' : X.S) (_ : y' = y), pullTerm X κ A y v (X.ds φ y) = pullTerm X κ A y' v ((X.withJ κ).ds φ' y') := by rintro y _ rfl; rw [e2]
      exact k4 _ _ e1
    exact ⟨φ', h3, h1.congr (s₁ := s) e, fun hΓ k m => (h2 hΓ k m).congr (s₁ := s) e⟩

theorem hasFrame_pullTerm (hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U) : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame B' (pullTerm X κ A) U := fun x hx => by
  obtain ⟨U, hU, V, i₁, i₂, i₃, Φ, rfl⟩ := hE x hx
  have e : x = Φ.x := Φ.pt x hU hx
  exact ⟨Φ.U ∩ N, ⟨hU, a.sub hx⟩, V, i₁, i₂, i₃, a.frame Φ (e ▸ hx), rfl⟩

end Shifted

/-! ## 2. Maps -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ)
  {X : NodedSurface} {W : EndSystem X} {a : X.S → ℝ} {u : X.S → Q} {κ : AlmostComplexStructure E2 X.S} {N : Set X.S} (hNo : IsOpen N) (hW : W.pts ⊆ N) (hκ : ∀ y ∈ N, κ.J y = X.j.J y)

include hNo hW hκ in
theorem eventually_eq_of_nhds : ∀ x ∈ W.pts, ∀ᶠ z in 𝓝 x, κ.J z = X.j.J z := fun x hx => by filter_upwards [hNo.mem_nhds (hW hx)] with z hz using hκ z hz

/-- **The data at the punctures for `κ`**: the same coordinates, restricted to `N`. -/
def _root_.SFT.OrbitData.withJ (𝒪 : OrbitData W J a u) : OrbitData (W.withJ κ) J a u where
  φ := fun x : W.Γ => (𝒪.φ x).restrOpen N hNo
  ε := fun x : W.Γ => 𝒪.ε x
  c := fun x : W.Γ => 𝒪.c x
  P := fun x : W.Γ => 𝒪.P x
  γ := fun x : W.Γ => 𝒪.γ x
  end_ := fun x : W.Γ => by
    have h := 𝒪.end_ x
    refine ⟨h.sign, h.reeb, h.mem, h.adm, ⟨⟨h.end_.hol.1, hW (Or.inl x.2)⟩, h.end_.hol.2.1, fun y hy => ?_⟩, h.end_.smooth, h.end_.per, h.end_.eq, h.end_.a_cls, h.end_.u_cls⟩
    obtain ⟨h1, h2⟩ := h.end_.hol.2.2 y hy.1
    refine ⟨h1, fun v => ?_⟩
    have h3 := h2 v
    rw [← hκ y hy.2] at h3
    exact h3
  ψ := fun x : W.Γ => 𝒪.ψ x
  hψ := fun x : W.Γ => 𝒪.hψ x

theorem _root_.SFT.OrbitData.Uses.withJ {𝒪 : OrbitData W J a u} {d : WeightSelector J} {k m : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) : (𝒪.withJ hNo hW hκ).Uses 𝔉 m := ⟨fun x : W.Γ => hU.ψ_eq x, fun x : W.Γ => hU.w_eq x⟩

attribute [local instance] Shifted.dec Shifted.fin

variable (h₀ : W.IsSmoothCylMap J.Jtilde a u) (h' : (W.withJ κ).IsSmoothCylMap J.Jtilde a u) (hi : ∀ y, Injective (shiftJ X.j κ y)) {ℓ m : ℕ}

include hNo hW hκ hi in
/-- **The bundle of `(a, u)` for `j` and `κ`.** -/
theorem Shifted.map : Shifted κ N (mapBundle 𝒜 h₀) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (Shifted.pullTerm X κ (mapTerm 𝒜 a u)) := ⟨hNo, hW, hκ, hi, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

variable {𝒜 h₀ h'} {𝒪 : OrbitData W J a u} (s : Shifted κ N (mapBundle 𝒜 h₀) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (Shifted.pullTerm X κ (mapTerm 𝒜 a u)))
  (L : LimFrames 𝒜 h₀ 𝒪) (L' : LimFrames 𝒜 h' (𝒪.withJ hNo hW hκ))

/-- The frames for `j`, restricted to `N`, and the frames for `κ` have the same model. -/
def Shifted.endIso : EndIso (s.frames L.pf) L'.pf where
  γ := fun _ : W.Γ => .refl ℝ _
  chart := fun x : W.Γ => by
    have h1 := L'.chart x
    have h2 := L.chart x
    refine h1.trans ?_
    change (𝒪.φ x).restrOpen N hNo = (L.Θ x).φ.restrOpen N s.isOpen
    rw [h2]
  cx := fun x : W.Γ => fun v => congrArg (fun C : ComplexStr (SumV (GWMemoir.StdE (n - 1))) => C.J v) ((L.cx x).trans (L'.cx x).symm)
  loop := fun x : W.Γ => fun t v => congrArg (fun C : SmLoop (SumV (GWMemoir.StdE (n - 1))) => C.1 t v) ((L.loop x).trans (L'.loop x).symm)

theorem Shifted.lim_endIso : (s.endIso hNo hW hκ L L').Lim (BunMap.one (isMatched_mapBundle 𝒜 h')) := fun x k m => by
  have hx : (L'.Θ x).x = (L.Θ x).x := (L'.at_x x).trans (L.at_x x).symm
  have hp : (L.Θ x).x ∈ W.pts := by rw [L.at_x x]; exact Or.inl x.2
  have hc : (L'.Θ x).φ = (s.frame (L.Θ x) hp).φ := (s.endIso hNo hW hκ L L').chart x
  have k1 : ∀ k m, P1WiEnd k ((W.withJ κ).w m (s.frame (L.Θ x) hp).x) fun p => (s.frame (L.Θ x) hp).Λ ((X.withJ κ).polar (s.frame (L.Θ x) hp).φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2) := fun k m => L.limG x k m
  have k2 : ∀ k m, P1WiEnd k ((W.withJ κ).w m (s.frame (L.Θ x) hp).x) fun p => (L'.Θ x).Λ' ((X.withJ κ).polar (s.frame (L.Θ x) hp).φ p) - oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2) := fun k m => by
    have h1 := L'.limL x k m
    rw [hc, hx] at h1
    exact h1
  have g1 : ContDiff ℝ ∞ fun t : ℝ => oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.smooth_rate (contDiff_oG (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)
  have g2 : ∀ t : ℝ, oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (t + 1)) = oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.oG_per (𝒜 := 𝒜) (𝒪 := 𝒪) x
  have g3 : ContDiff ℝ ∞ fun t : ℝ => oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.smooth_rate (contDiff_oL (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)
  have g4 : ∀ t : ℝ, oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * (t + 1)) = oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) := LimFrames.oL_per (𝒜 := 𝒜) (𝒪 := 𝒪) x
  have g5 : ∀ (t : ℝ) v, oL 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) (oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * t) v) = v := fun t v => oL_oG 𝒜 (𝒪.end_ x).reeb (𝒪.isFor x) _ v
  have hU : (s.frame (L.Θ x) hp).x ∈ (s.frame (L.Θ x) hp).U := ⟨L.mem x, s.sub hp⟩
  have k3 := lim_inFrames_one (W := W.withJ κ) (B := mapBundle 𝒜 h') (isMatched_mapBundle 𝒜 h') (Φ := s.frame (L.Θ x) hp) (Φ' := L'.Θ x) hc hx hp hU g1 g2 g3 g4 g5 k1 k2 k m
  exact k3

variable {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

theorem Shifted.ors_endIso (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : (s.endIso hNo hW hκ L L').ors hℓ (L.ends hU hk) = L'.ends (hU.withJ hNo hW hκ) hk := funext fun x =>
  (glue_mapE_refl hk _ _ ((L.cx x).trans (L'.cx x).symm) ((L.loop x).trans (L'.loop x).symm) ((s.endIso hNo hW hκ L L').w_eq m x) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

variable [Fintype W.Γ] [DecidableEq W.Γ] (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **The orientation obtained with the frames for `j` is `mapOr` for `κ`**, up to the compact change of the term of order zero. -/
theorem Shifted.tr_eq_mapOr {hA' : (mapBundle 𝒜 h').IsZeroOrder (Shifted.pullTerm X κ (mapTerm 𝒜 a u))} {hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h') (Shifted.pullTerm X κ (mapTerm 𝒜 a u)) U}
    (𝒞 : Cuts (s.frames L.pf) (isMatched_mapBundle 𝒜 h') hℓ m) {r : Or (crF m (isMatched_mapBundle 𝒜 h') hℓ hA' hE')}
    (hr : IsSurfOr (W := W.withJ κ) (𝓕 := s.frames L.pf) 𝒞 (isCxMatched_mapBundle 𝒜 h') hA' hE' (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse r) :
    ∃ hc : Cpt (crF m (isMatched_mapBundle 𝒜 h') hℓ hA' hE') (floorSec 𝒜 h' (𝒪.withJ hNo hW hκ).hasOrbitEnds hℓ m), tr hc r = mapOr 𝒜 h' hℓ (hU.withJ hNo hW hκ) hl hl' := by
  obtain ⟨L'⟩ := LimFrames.nonempty 𝒜 h' (𝒪.withJ hNo hW hκ)
  obtain ⟨𝒞', -⟩ := SFT.Orientation.exists_cuts (hB := isMatched_mapBundle 𝒜 h') (hℓ := hℓ) (m := m) (𝓕 := L'.pf) (N := fun _ => univ) fun _ => univ_mem
  have h2 := IsSurfOr.tr (s.lim_endIso hNo hW hκ L L') (hA₁ := isZeroOrder_mapTerm 𝒜 h') (hE₁ := exists_mapFrame 𝒜 h' (𝒪.withJ hNo hW hκ).hasOrbitEnds) 𝒞' hr
  rw [s.ors_endIso hNo hW hκ L L' hℓ hU] at h2
  exact ⟨_, eq_mapOr 𝒜 h' hℓ (hU.withJ hNo hW hκ) hl hl' L' 𝒞' h2⟩

include s hU in
/-- The operator with the term `A ∘ χ` differs from the linearized operator for `κ` by a compact operator. -/
theorem Shifted.cpt_floorSec (hA' : (mapBundle 𝒜 h').IsZeroOrder (Shifted.pullTerm X κ (mapTerm 𝒜 a u))) (hE' : ∀ x ∈ (W.withJ κ).pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 h') (Shifted.pullTerm X κ (mapTerm 𝒜 a u)) U) :
    Cpt (crF m (isMatched_mapBundle 𝒜 h') hℓ hA' hE') (floorSec 𝒜 h' (𝒪.withJ hNo hW hκ).hasOrbitEnds hℓ m) := by
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h₀ 𝒪
  obtain ⟨𝒞, -⟩ := SFT.Orientation.exists_cuts (hB := isMatched_mapBundle 𝒜 h') (hℓ := hℓ) (m := m) (𝓕 := s.frames L.pf) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨r, hr, -⟩ := exists_unique_surfOr (W := W.withJ κ) (𝓕 := s.frames L.pf) 𝒞 (isCxMatched_mapBundle 𝒜 h') hA' hE' (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) (List.nodup_reverse.2 (Finset.nodup_toList (Finset.univ (α := W.Γ)))) fun x => List.mem_reverse.2 (Finset.mem_toList.2 (Finset.mem_univ x))
  exact (s.tr_eq_mapOr hNo hW hκ L hℓ hU (Finset.nodup_toList (Finset.univ (α := W.Γ))) (fun x => Finset.mem_toList.2 (Finset.mem_univ x)) 𝒞 hr).choose

/-- **The orientations `mapOr` for `κ_p` are continuous in `p`.** `κ_p` is a smooth family over an open convex set `V` of parameters, `κ_p = j` on a neighbourhood `N` of the punctures and nodal points. The operators are those with the terms `A ∘ χ_p`, on the sections and forms for `j`; they differ from the linearized operators for `κ_p` by compact operators (`Shifted.cpt_floorSec`). -/
theorem isOrn_mapOr_withJ {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {κ : P → AlmostComplexStructure E2 X.S} {V : Set P} (hV : IsOpen V) (hVc : Convex ℝ V) (hVn : V.Nonempty) (hs : ∀ p ∈ V, SmoothJ κ p)
    (hκ : ∀ p : V, ∀ y ∈ N, (κ p).J y = X.j.J y) {h' : ∀ p : V, (W.withJ (κ p)).IsSmoothCylMap J.Jtilde a u}
    (s : ∀ p : V, Shifted (κ p) N (mapBundle 𝒜 h₀) (mapBundle 𝒜 (h' p)) (mapTerm 𝒜 a u) (Shifted.pullTerm X (κ p) (mapTerm 𝒜 a u))) {hA' : ∀ p : V, (mapBundle 𝒜 (h' p)).IsZeroOrder (Shifted.pullTerm X (κ p) (mapTerm 𝒜 a u))}
    {hE' : ∀ p : V, ∀ x ∈ (W.withJ (κ p)).pts, ∃ U, x ∈ U ∧ HasFrame (mapBundle 𝒜 (h' p)) (Shifted.pullTerm X (κ p) (mapTerm 𝒜 a u)) U}
    (hc : ∀ p : V, Cpt (crF m (isMatched_mapBundle 𝒜 (h' p)) hℓ (hA' p) (hE' p)) (floorSec 𝒜 (h' p) (𝒪.withJ hNo hW (hκ p)).hasOrbitEnds hℓ m)) :
    IsOrn (fun p : V => (s p).op (m := m) (isMatched_mapBundle 𝒜 h₀) (isMatched_mapBundle 𝒜 (h' p)) hℓ (hA' p) (hE' p))
      fun p => conjOr ((s p).secI (isMatched_mapBundle 𝒜 h₀) (isMatched_mapBundle 𝒜 (h' p)) (hℓ.trans (Nat.le_succ ℓ)) m).symm ((s p).formI hℓ m).symm (conjOp_spec _ _ _)
        (tr (hc p).symm (mapOr 𝒜 (h' p) hℓ (hU.withJ hNo hW (hκ p)) hl hl')) := by
  have : ContractibleSpace V := hVc.contractibleSpace hVn
  have : LocallyPathConnectedSpace V := hV.locallyPathConnectedSpace
  obtain ⟨L⟩ := LimFrames.nonempty 𝒜 h₀ 𝒪
  have key : ∀ p : V, ∃ 𝒞 : Cuts ((s p).frames L.pf) (isMatched_mapBundle 𝒜 (h' p)) hℓ m, IsSurfOr (W := W.withJ (κ p)) (𝓕 := (s p).frames L.pf) 𝒞 (isCxMatched_mapBundle 𝒜 (h' p)) (hA' p) (hE' p) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse
      (tr (hc p).symm (mapOr 𝒜 (h' p) hℓ (hU.withJ hNo hW (hκ p)) hl hl')) := fun p => by
    obtain ⟨𝒞, -⟩ := SFT.Orientation.exists_cuts (hB := isMatched_mapBundle 𝒜 (h' p)) (hℓ := hℓ) (m := m) (𝓕 := (s p).frames L.pf) (N := fun _ => univ) fun _ => univ_mem
    obtain ⟨r, hr, -⟩ := exists_unique_surfOr (W := W.withJ (κ p)) (𝓕 := (s p).frames L.pf) 𝒞 (isCxMatched_mapBundle 𝒜 (h' p)) (hA' p) (hE' p) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) (List.nodup_reverse.2 hl) fun x => List.mem_reverse.2 (hl' x)
    obtain ⟨hc', e⟩ := (s p).tr_eq_mapOr hNo hW (hκ p) L hℓ hU hl hl' 𝒞 hr
    refine ⟨𝒞, ?_⟩
    rw [← e, tr_trans _ _ (Cpt.refl _), tr_self]
    exact hr
  choose 𝒞 h𝒞 using key
  exact Shifted.isOrn_surfOr_of_smooth (κ := κ) (V := V) s (fun p => isMatched_mapBundle 𝒜 (h' p)) (isCxMatched_mapBundle 𝒜 h₀) hV hs (isZeroOrder_mapTerm 𝒜 h₀) (exists_mapFrame 𝒜 h₀ 𝒪.hasOrbitEnds) h𝒞

end SFT.Orientation
