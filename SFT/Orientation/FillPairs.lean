import SFT.Filler.SectionFredholmFibre

/-!
# The splicing projection and the filler at the pairs of a building, for fixed parameters

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

At a pair `j` of the building the parameters are `(r, c^x, c^y, m, ϑ)`, respectively `(a, w)`. For fixed parameters the splicing projection `π` and the filler `F` are bounded linear operators on the pairs of maps on the two half-cylinders.

* `unE`, `sdE`, `SameE`: the pair of maps of an element at the pair `j`, its values, and equality of the parameters.
* **`PairOps`**: the operators `π`, `F` and their properties: `F π = 0`; the property `π k = k` holds if `k` is zero for `s ≥ s₁`; every pair of forms in the kernel of the projection of the forms is `F k` with `π k = 0`, and `k` is smooth if the forms are.
* **`exists_pairOps`**: they exist for all parameters near the centre.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} {C : SecCoord X 𝒜 h}

/-! ## 1. The elements at a pair -/

/-- The pairs of maps at the pair `j`. -/
abbrev pairX (X : ChartData δ) (j : Pr X.B) : ScBanach := pairSc 3 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))

/-- The pair of maps of an element. -/
def unE (C : SecCoord X 𝒜 h) : ∀ j : Pr X.B, El C.Λ (toRN (finrank ℝ E)) j → (pairX X j) 0
  | .inl _, x => unswapSc (finrank ℝ E) _ _ _ 0 x.2
  | .inr _, x => unswapSc (finrank ℝ E) _ _ _ 0 x.2

/-- The element with the parameters of `x` and the pair of maps `k`. -/
def putE (C : SecCoord X 𝒜 h) : ∀ j : Pr X.B, El C.Λ (toRN (finrank ℝ E)) j → (pairX X j) 0 → El C.Λ (toRN (finrank ℝ E)) j
  | .inl z, x, k => (x.1, swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0 k)
  | .inr _, x, k => (x.1, swapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) 0 k)

/-- Equality of the parameters. -/
def SameE (C : SecCoord X 𝒜 h) : ∀ j : Pr X.B, El C.Λ (toRN (finrank ℝ E)) j → El C.Λ (toRN (finrank ℝ E)) j → Prop
  | .inl _, x, x' => x.1 = x'.1
  | .inr _, x, x' => x.1 = x'.1

/-- The values of a pair of maps on the two half-cylinders. -/
def sdE (X : ChartData δ) (j : Pr X.B) (b : Bool) (k : (pairX X j) 0) (z : ℝ × ℝ) : Tgt (finrank ℝ E) :=
  cond b (valN (swapSc (finrank ℝ E) (wtP X j) (wtP_pos X j).le (wtP_mono X j) 0 k) (dnP z)) (valP (swapSc (finrank ℝ E) (wtP X j) (wtP_pos X j).le (wtP_mono X j) 0 k) (upP z))

section Elements

variable {j : Pr X.B} {x x' : El C.Λ (toRN (finrank ℝ E)) j}

lemma sameE_refl : SameE C j x x := by rcases j with z | e <;> rfl

lemma unE_putE (k : (pairX X j) 0) : unE C j (putE C j x k) = k := by rcases j with z | e <;> rfl

lemma sameE_putE (k : (pairX X j) 0) : SameE C j (putE C j x k) x := by rcases j with z | e <;> rfl

lemma sdE_sub (b : Bool) (k k' : (pairX X j) 0) (z : ℝ × ℝ) : sdE X j b (k - k') z = sdE X j b k z - sdE X j b k' z := by
  unfold sdE
  rw [map_sub]
  cases b
  · exact valP_sub_sc _ _ _
  · exact valN_sub_sc _ _ _

/-- **Elements with equal parameters** differ by the values of the difference of the pairs of maps. -/
lemma hlf_sub (hs : SameE C j x' x) (b : Bool) (z : ℝ × ℝ) : hlf C.Λ (toRN (finrank ℝ E)) j b x' z - hlf C.Λ (toRN (finrank ℝ E)) j b x z = sdE X j b (unE C j x' - unE C j x) z := by
  rw [sdE_sub]
  rcases j with i | e
  · rw [hlf_iface, hlf_iface, show x'.1 = x.1 from hs, add_sub_add_left_eq_sub]
    cases b <;> rfl
  · have h1 : x'.1 = x.1 := hs
    rw [hlf_node, hlf_node]
    cases b
    · change x'.1 + _ - (x.1 + _) = _
      rw [h1, add_sub_add_left_eq_sub]; rfl
    · change x'.1 + _ - (x.1 + _) = _
      rw [h1, add_sub_add_left_eq_sub]; rfl

/-- The projection does not change the parameters. -/
lemma sameE_pjE (ρ : Fin X.B.top → ℝ) (α : FloorNode X.B → ℂ) : SameE C j (pjE C ρ α j x) x := by rcases j with z | e <;> rfl

lemma SameE.trans {x'' : El C.Λ (toRN (finrank ℝ E)) j} (h1 : SameE C j x x') (h2 : SameE C j x' x'') : SameE C j x x'' := by
  rcases j with z | e
  · exact Eq.trans (α := W4) h1 h2
  · exact Eq.trans (α := Tgt (finrank ℝ E)) h1 h2

lemma SameE.symm (h1 : SameE C j x x') : SameE C j x' x := by
  rcases j with z | e
  · exact Eq.symm (α := W4) h1
  · exact Eq.symm (α := Tgt (finrank ℝ E)) h1

end Elements
/-! ## 2. The operators -/

variable (𝒵 : ∀ z, IfaceChart C z) (𝒩 : ∀ e, NodeChart C e)

/-- **The splicing projection and the filler at the pair `j`**, for the parameters of the point `p`. -/
structure PairOps (p : (KSrc X 𝒜 h) 0) (j : Pr X.B) where
  /-- the splicing projection -/
  π : (pairX X j) 0 →L[ℝ] (pairX X j) 0
  /-- the filler -/
  F : (pairX X j) 0 →L[ℝ] (pairY X j) 0
  π_π : ∀ k, π (π k) = π k
  F_π : ∀ k, F (π k) = 0
  pjE_eq : ∀ x, SameE C j x (readK C j p) → unE C j (pjE C p.1.1 p.1.2.1 j x) = π (unE C j x)
  fill_eq : ∀ q : (KSrc X 𝒜 h) 0, q.1.1 = p.1.1 → q.1.2.1 = p.1.2.1 → SameE C j (readK C j q) (readK C j p) → fillEl 𝒵 𝒩 j q = F (unE C j (readK C j q))
  loc : ∀ k, (∀ b (z : ℝ × ℝ), C.T.s₁ ≤ z.1 → sdE X j b k z = 0) → π k = k
  surj : ∀ y ∈ (pairY X j).smooth, SFT.gluCut 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) X.hβ (Option (Fin (finrank ℝ E))) (aK C j p) 0 y = 0 → ∃ k ∈ (pairX X j).smooth, π k = 0 ∧ F k = y

section Neck

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {β : ℝ → ℝ} (hβ : IsCutoff β) {v : P}

/-- **The solution of `F k = y`, `π k = 0` is smooth if `y` is**, for a neck. -/
theorem exists_fillOp_smooth (hv : v ∈ N.D ∩ N.C) (hF : N.a v ≠ 0 → N.IsoAt hℓ δ h0 hmono hβ v) {y : (pairSc ℓ δ h0 hmono (Option ι)) 0} (hy : y ∈ (pairSc ℓ δ h0 hmono (Option ι)).smooth)
    (h1 : SFT.gluCut ℓ δ h0 hmono hβ (Option ι) (N.a v) 0 y = 0) :
    ∃ k ∈ (pairSc (ℓ + 1) δ h0 hmono (Option ι)).smooth, N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ v 0 k = 0 ∧ N.fillOp hℓ δ h0 hmono hβ v 0 k = y := by
  have ha := N.small v hv.1
  have h2 : rhoOp ℓ δ h0 hmono hβ (N.a v) 0 y = 0 := by rw [← rhoOp_gluCut hβ ha, h1, map_zero]
  obtain ⟨k, k1, k2⟩ := N.exists_fillOp_eq hℓ hβ hv hF 0 y h2
  refine ⟨k, (ScScale.mem_smooth_iff _).2 fun m => ?_, k1, k2⟩
  obtain ⟨y', hy'⟩ := (ScScale.mem_smooth_iff _).1 hy m
  have h3 : rhoOp ℓ δ h0 hmono hβ (N.a v) m y' = 0 := (pairSc ℓ δ h0 hmono (Option ι)).toBase_injective m (by rw [ScOperator.toBase_comm, hy', h2, map_zero])
  obtain ⟨k', k3, k4⟩ := N.exists_fillOp_eq hℓ hβ hv hF m y' h3
  refine ⟨k', ?_⟩
  have h4 : N.projOp (ℓ := ℓ + 1) (by omega) δ h0 hmono hβ v 0 ((pairSc (ℓ + 1) δ h0 hmono (Option ι)).toBase m k') = 0 := by rw [← ScOperator.toBase_comm, k3, map_zero]
  have h5 : N.fillOp hℓ δ h0 hmono hβ v 0 ((pairSc (ℓ + 1) δ h0 hmono (Option ι)).toBase m k') = y := by rw [← ScOperator.toBase_comm, k4, hy']
  have h6 := N.projOp_eq_self_of_fillOp hℓ hβ hv hF 0 ((pairSc (ℓ + 1) δ h0 hmono (Option ι)).toBase m k' - k) (by rw [map_sub, h5, k2, sub_self])
  rw [map_sub, h4, k1, sub_self] at h6
  exact sub_eq_zero.1 h6.symm

end Neck

/-- **The projection at an interface pair is the one of the neck along the orbit**, for the same parameters. -/
theorem ifProj_eq_neck {z : IfacePair X.B} (Z : IfaceChart C z) (ρ : Fin X.B.top → ℝ) (v : ℝ × Par4) (hr : v.1 = ρ (ifaceIdx X.hB z)) (hvD : v ∈ (Z.nk 0).D) (hv0 : 0 ≤ v.1) (k : (WeightedOrbit.sc (kOrb C.Λ (toRN (finrank ℝ E)) z)) 0) :
    ifProj (mem_kOrb C.Λ (toRN (finrank ℝ E)) z) X.hβ (kB C.Λ (toRN (finrank ℝ E)) z) (kk_ne C.Λ (toRN (finrank ℝ E)) z) (ρ (ifaceIdx X.hB z)) v.2 k =
      swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0
        ((Z.nk 0).projOp (ℓ := 3) (by norm_num) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unswapSc (finrank ℝ E) _ _ _ 0 k)) := by
  have hT : perOf X.B z.1.1 = Z.P.1.T := Z.perOf_eq
  have hk : covOf X.B z.1.1 = Z.P.1.k := by rw [covOf, Z.orbit]; rfl
  have hloop : kLoop C.Λ (toRN (finrank ℝ E)) z = hatLoop Z.c := funext fun θ => by
    have h1 : C.κ z.1.1 = C.Λ.ch (.inl z) := C.Λ.ch_eq (.inl z, false)
    rw [kLoop, hatLoop, ← h1, Z.chart, Z.loop]; rfl
  have hvel : ∀ u : ℝ, loopVel (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) u = toRN (finrank ℝ E) (deriv Z.c.hat u) := fun u => by
    rw [← deriv_hatLoop Z.c Z.γ.2 u, ← hloop]; rfl
  have hG : velG (orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) 0 = Z.c.energy := by
    rw [velG, OrbitChart.energy, intervalIntegral.integral_of_le zero_le_one]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [velAverage_zero, add_zero]
    rw [hvel, PiLp.inner_apply]
    rfl
  have hcore : IsCoreLoops (kB C.Λ (toRN (finrank ℝ E)) z) (Z.c.loops Z.γ.2 Z.hA Z.P.1.k) := by
    have hB : (kB C.Λ (toRN (finrank ℝ E)) z).ρ 0 = Z.c.energy⁻¹ := by
      have h1 := (kB C.Λ (toRN (finrank ℝ E)) z).eq 0 (by rw [abs_zero]; exact (kB C.Λ (toRN (finrank ℝ E)) z).η_pos)
      rw [hG] at h1
      exact eq_inv_of_mul_eq_one_left h1
    refine ⟨fun i u => ?_, fun i u => ?_, fun i u => ?_, fun i u => ?_⟩
    · cases i <;> rfl
    · rw [hvel]; cases i <;> rfl
    · cases i <;> rfl
    · rw [hvel, hB]
      cases i with
      | none => exact (mul_zero _).symm
      | some i => rfl
  have hk0 : ((Z.P.1.k : ℕ) : ℤ) ≠ 0 := by exact_mod_cast k_ne_zero Z.P.1
  have key := linProj_eq_orbitNeck X.hβ (contDiff_orbitLoop (mem_kOrb C.Λ (toRN (finrank ℝ E)) z)) (kB C.Λ (toRN (finrank ℝ E)) z) hk0 Z.P.1.T hcore 0 hvD hv0 k
  have hc : cenPar 0 v = (ρ (ifaceIdx X.hB z), v.2) := by rw [cenPar, zero_add, hr]
  rw [hc] at key
  exact Eq.trans (linProj_congr X.hβ _ _ _ _ (congrArg Nat.cast hk) hT _ _) key

/-- The same at a node. -/
theorem ndProj_eq_neck {e : FloorNode X.B} (Z : NodeChart C e) (v : ℂ × (Fin (finrank ℝ E) → ℝ)) (hv : ‖v.1‖ < 1 / 4) (k : (orbitSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _)) 0) :
    ndProj X.hβ v.1 0 k = swapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) 0
      ((nodeVarNeck Z.hA 0).projOp (ℓ := 3) (by norm_num) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unswapSc (finrank ℝ E) _ _ _ 0 k)) :=
  projOp_congr X.hβ (nodeVarNeck Z.hA 0) (ndNeck (finrank ℝ E)) (p := v) (p' := v.1) ⟨mem_ball_zero_iff.2 hv, mem_univ _⟩ (mem_ndNeck hv) rfl (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) k

/-- The operators at an interface pair. -/
theorem exists_pairOps_iface {p : (KSrc X 𝒜 h) 0} (hp : DomK C p) (hs : ∀ j, aK C j p ≠ 0 → C.T.s₁ ≤ glLength (aK C j p) / 2 - 1) (z : IfacePair X.B) : Nonempty (PairOps 𝒵 𝒩 p (.inl z)) := by
  have hv : vIf C z p ∈ ((𝒵 z).nk 0).D ∩ ((𝒵 z).nk 0).C := (𝒵 z).mem_D hp
  have ha : ((𝒵 z).nk 0).a (vIf C z p) = aK C (.inl z) p := (𝒵 z).a_eq p
  have key := fun k => ifProj_eq_neck (𝒵 z) p.1.1 (vIf C z p) rfl hv.1 hv.2 k
  refine ⟨{
    π := ((𝒵 z).nk 0).projOp (ℓ := 3) (by norm_num) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vIf C z p) 0
    F := ((𝒵 z).nk 0).fillOp (ℓ := 2) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vIf C z p) 0
    π_π := fun k => ((𝒵 z).nk 0).projOp_idem (by norm_num) X.hβ hv 0 k
    F_π := fun k => ((𝒵 z).nk 0).fillOp_projOp le_rfl X.hβ hv 0 k
    pjE_eq := fun x hx => ?_
    fill_eq := fun q h1 h2 h3 => ?_
    loc := fun k hk => ?_
    surj := fun y hy hy' => exists_fillOp_smooth ((𝒵 z).nk 0) le_rfl X.hβ hv (fun _ => isoAt_iface X.hβ (𝒵 z).orbit (𝒵 z).rep (𝒵 z).c (𝒵 z).hA (𝒵 z).ext 0 _) hy (by rw [ha]; exact hy') }⟩
  · obtain ⟨x1, x2⟩ := x
    obtain rfl : x1 = (vIf C z p).2 := hx
    exact congrArg (unswapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0) (key x2)
  · have e1 : vIf C z q = vIf C z p := Prod.ext (congrFun h1 _) h3
    exact congrArg (fun v => ((𝒵 z).nk 0).fillOp (ℓ := 2) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unE C (.inl z) (readK C (.inl z) q))) e1
  · have h0 := (key 0).trans ((congrArg _ ((congrArg _ (map_zero _)).trans (map_zero _))).trans (map_zero _))
    have h2 := ifProj_local (mem_kOrb C.Λ (toRN (finrank ℝ E)) z) X.hβ (kk_ne C.Λ (toRN (finrank ℝ E)) z) (hp.1 _) (hp.2 (.inl z)).1 (s₁ := C.T.s₁) (fun h => hs (.inl z) (glE_iface_ne' hp.1 (hp.2 (.inl z)) h)) h0
      (h₂ := swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0 k) fun q hq =>
        ⟨congrArg (_ + ·) ((hk false q hq).trans (valP_zero_sc _ _ _ _ _).symm), congrArg (_ + ·) ((hk true q hq).trans (valN_zero_sc _ _ _ _ _).symm)⟩
    exact congrArg (unswapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0) ((key _).symm.trans h2)

/-- The operators at a node. -/
theorem exists_pairOps_node {p : (KSrc X 𝒜 h) 0} (hp : DomK C p) (hs : ∀ j, aK C j p ≠ 0 → C.T.s₁ ≤ glLength (aK C j p) / 2 - 1) (e : FloorNode X.B) (hn : ∀ a x, (𝒩 e).A (a, nodeW C e p) ((𝒩 e).A (a, nodeW C e p) x) = -x) :
    Nonempty (PairOps 𝒵 𝒩 p (.inr e)) := by
  have hv : vNd C e p ∈ (nodeVarNeck (𝒩 e).hA 0).D ∩ (nodeVarNeck (𝒩 e).hA 0).C := (𝒩 e).mem_D hp
  have key := fun k => ndProj_eq_neck (𝒩 e) (vNd C e p) (hp.2 (.inr e)) k
  refine ⟨{
    π := (nodeVarNeck (𝒩 e).hA 0).projOp (ℓ := 3) (by norm_num) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vNd C e p) 0
    F := (nodeVarNeck (𝒩 e).hA 0).fillOp (ℓ := 2) le_rfl (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vNd C e p) 0
    π_π := fun k => (nodeVarNeck (𝒩 e).hA 0).projOp_idem (by norm_num) X.hβ hv 0 k
    F_π := fun k => (nodeVarNeck (𝒩 e).hA 0).fillOp_projOp le_rfl X.hβ hv 0 k
    pjE_eq := fun x hx => ?_
    fill_eq := fun q h1 h2 h3 => ?_
    loc := fun k hk => ?_
    surj := fun y hy hy' => exists_fillOp_smooth (nodeVarNeck (𝒩 e).hA 0) le_rfl X.hβ hv (fun _ => isoAt_nodeVar X.hβ (𝒩 e).hA fun x => hn _ x) hy hy' }⟩
  · exact congrArg (unswapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) 0) (key x.2)
  · have e1 : vNd C e q = vNd C e p := Prod.ext (congrFun h2 _) (congrArg (fun w : Tgt (finrank ℝ E) => (toRN (finrank ℝ E)).symm w.2) h3)
    exact congrArg (fun v => (nodeVarNeck (𝒩 e).hA 0).fillOp (ℓ := 2) le_rfl (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unE C (.inr e) (readK C (.inr e) q))) e1
  · have h2 := ndProj_local X.hβ (a := p.1.2.1 e) (hp.2 (.inr e)) (s₁ := C.T.s₁) (zero_le_one.trans C.T.one_le) (hs (.inr e)) (h := 0) (map_zero _)
      (h' := swapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) 0 k) fun q hq => ⟨(hk false q hq).trans (valP_zero_sc _ _ _ _ _).symm, (hk true q hq).trans (valN_zero_sc _ _ _ _ _).symm⟩
    exact congrArg (unswapSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) 0) ((key _).symm.trans h2)

/-- **The operators exist** at every pair, if the necks are defined at `p`, long enough, and `J̃² = -1` at the values at the nodes. -/
theorem exists_pairOps {p : (KSrc X 𝒜 h) 0} (hp : DomK C p) (hs : ∀ j, aK C j p ≠ 0 → C.T.s₁ ≤ glLength (aK C j p) / 2 - 1) (hn : ∀ e a x, (𝒩 e).A (a, nodeW C e p) ((𝒩 e).A (a, nodeW C e p) x) = -x) :
    ∀ j : Pr X.B, Nonempty (PairOps 𝒵 𝒩 p j)
  | .inl z => exists_pairOps_iface 𝒵 𝒩 hp hs z
  | .inr e => exists_pairOps_node 𝒵 𝒩 hp hs e (hn e)

end SFT.Filler
