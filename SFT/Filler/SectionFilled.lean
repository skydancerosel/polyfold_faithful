import SFT.Filler.SectionInsert

/-!
# The filled section at a smooth building: charts at the pairs and the fillers

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3; HWZ, *Polyfold and Fredholm Theory* (Springer 2021), Definition 3.1.7.

`F = fwd ∘ inclK` is the chart by sections, `kfix` the retraction with fixed parameters, `s` the Cauchy–Riemann section, `A` the change of the fibres. Put

`f(p) = A s(F(kfix p)) + Σ_j Ins_j G_j(p)`,

where `G_j(p)` is the filler `fillOp` of the neck of the pair `j`, applied to the reading of the section, and `Ins_j` the operator of `exists_insE`.

* `IfaceChart`, `NodeChart`: the charts and the extensions of `J̃` in which the filled operators are formed; `nonempty_ifaceChart`, `nonempty_nodeChart`.
* `crEl`, `fillEl`: the two summands of `fillLvl` at a pair.
* `secK`: the section `A s(F(kfix p))`. Its readings, and the properties of `f`, are in `SFT/Filler/SectionCR`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck
open SFT.Fredholm (Ambient OrbitChart k_ne_zero)
open SFT.Orbit (vecE)

/-- `S¹ = ℝ/ℤ`. -/
local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Filler

/-! ## 1. The two summands of the filled operator -/

section Two

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] (N : NeckData P (Option ι) κ) (Dx Dy : SFT.Orbit.CRData P ι)
  {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (δ : ℕ → ℝ) (h0 : 0 < δ 0) (hmono : StrictMono δ) {β : ℝ → ℝ} (hβ : IsCutoff β)

/-- **The first summand of `fillLvl`**: `π̂_a` of the Cauchy–Riemann operators of the two halves of the glued map of `π_v h`. -/
def crPart (m : ℕ) (v : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) : (pairSc ℓ δ h0.le hmono (Option ι)) m :=
  rhoOp ℓ δ h0.le hmono hβ (N.a v) m (crPair Dx Dy hℓ δ h0 hmono m (v, gluCut (ℓ + 1) δ h0.le hmono hβ (Option ι) (N.a v) m (N.projOp (ℓ := ℓ + 1) (by omega) δ h0.le hmono hβ v m h)))

lemma fillLvl_eq_add (m : ℕ) (v : P) (h : (pairSc (ℓ + 1) δ h0.le hmono (Option ι)) m) :
    fillLvl N Dx Dy hℓ δ h0 hmono hβ m v h = crPart N Dx Dy hℓ δ h0 hmono hβ m v h + N.fillOp hℓ δ h0.le hmono hβ v m h := rfl

end Two

open SFT BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u}

/-! ## 2. The charts at the pairs -/

/-- **The chart along the orbit of the interface pair `z`**, with the extension `A` of `J̃`: the data of the neck `OrbitChart.neck`. -/
structure IfaceChart (C : SecCoord X 𝒜 h) (z : IfacePair X.B) where
  P : orbits H
  γ : EmbeddedLoop E Q
  c : OrbitChart E (γ.1 : S¹ → Q) (Fin (finrank ℝ E))
  A : (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))
  hA : ContDiff ℝ ∞ A
  orbit : X.B.orbit z.1.1 = some P
  rep : γ ∈ P.1.reps
  loop : X.L.γ z.1.1 = γ.1
  chart : ⇑(C.κ z.1.1) = c.Φ
  ext : c.Extends J A
  /-- the splicing core is the image of the projection of the neck -/
  core : ∀ (ρ : Fin X.B.top → ℝ) (a : FloorNode X.B → ℂ) (x : El C.Λ (toRN (finrank ℝ E)) (.inl z)) (p₀ : Par4) (v : ℝ × Par4), cenPar p₀ v = (ρ (ifaceIdx X.hB z), x.1) →
    v ∈ (c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).D → 0 ≤ v.1 →
    (crE C.Λ (toRN (finrank ℝ E)) X.hβ ρ a (.inl z) x ↔ swapSc (finrank ℝ E) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) 0
      ((c.neck γ.2 hA (k_ne_zero P.1) P.1.T p₀).projOp (ℓ := 3) (by norm_num) (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ v 0 (unswapSc (finrank ℝ E) _ _ _ 0 x.2)) = x.2)

theorem nonempty_ifaceChart (C : SecCoord X 𝒜 h) (z : IfacePair X.B) : Nonempty (IfaceChart C z) := by
  obtain ⟨P, γ, c, A, hA, h1, h2, h3, h4, h5, h6⟩ := C.exists_neck z
  exact ⟨⟨P, γ, c, A, hA, h1, h2, h3, h4, h5, h6⟩⟩

/-- **The extension of `J̃` in the chart at the node `e`.** -/
structure NodeChart (C : SecCoord X 𝒜 h) (e : FloorNode X.B) where
  A : ℂ × (Fin (finrank ℝ E) → ℝ) → SFT.Orbit.Tgt (Fin (finrank ℝ E)) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))
  hA : ContDiff ℝ ∞ A
  near : ∀ᶠ q in 𝓝 (X.B.u (nodeL e)), ∀ a, IsChartJ J (C.κ (nodeL e)) (fun z => A (a, z)) q
  indep : ∀ a z, A (a, z) = A (0, z)

omit [FiniteDimensional ℝ E] [T2Space Q] in
/-- **In a given chart `J̃` is, near a point, a smooth function on `ℝ^ι`.** -/
theorem exists_chartJ {ι : Type} [Fintype ι] [FiniteDimensional ℝ E] (J : H.CompatibleJ) {κ : OpenPartialHomeomorph Q (ι → ℝ)} (hκ : IsDiffeoChart E κ) {q₀ : Q} (hq : q₀ ∈ κ.source) :
    ∃ A : (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι, ContDiff ℝ ∞ A ∧ ∀ᶠ q in 𝓝 q₀, IsChartJ J κ A q := by
  obtain ⟨χ, O₁, a1, a2, a3, -, a5, a6, -⟩ := exists_contDiff_cutoff (isClosed_singleton (x := κ q₀)) κ.open_target (singleton_subset_iff.2 (κ.map_source hq))
  refine ⟨fun x => χ x • ((SFT.idProd (A := E) (B := ι → ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) κ (κ.symm x))).comp
      ((J.Jtilde (κ.symm x)).comp (SFT.idProd (A := ι → ℝ) (B := E) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) κ.symm x)))),
    contDiff_cutoff_smul a1 κ.open_target a6 (SFT.Fredholm.contDiffOn_push J.toCylJ.smooth κ.open_target κ.open_source hκ.smooth_symm hκ.smooth κ.symm.mapsTo), ?_⟩
  filter_upwards [(κ.isOpen_inter_preimage a2).mem_nhds ⟨hq, a3 (mem_singleton _)⟩] with q hq a v
  have b1 : χ (κ q) = 1 := a5 _ hq.2
  have b0 : (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) κ.symm (κ q) : (ι → ℝ) →L[ℝ] E) ((mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) κ q : E →L[ℝ] (ι → ℝ)) v) = v := by
    have c1 := ((hκ.smooth_symm.contMDiffAt (κ.open_target.mem_nhds (κ.map_source hq.1))).mdifferentiableAt (by simp)).hasMFDerivAt
    have c2 := ((hκ.smooth.contMDiffAt (κ.open_source.mem_nhds hq.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have c3 : κ.symm ∘ κ =ᶠ[𝓝 q] id := by filter_upwards [κ.open_source.mem_nhds hq.1] with x hx using κ.left_inv hx
    exact congrArg (fun L : E →L[ℝ] E => L v) (hasMFDerivAt_unique ((c1.comp q c2).congr_of_eventuallyEq c3.symm) (hasMFDerivAt_id q))
  have b3 : SFT.idProd (A := ι → ℝ) (B := E) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) κ.symm (κ q)) (a, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) κ q : E →L[ℝ] (ι → ℝ)) v) = (a, v) :=
    (idProd_apply _ _).trans (Prod.ext rfl b0)
  have key : ∀ q', q' = q → (χ (κ q) • ((SFT.idProd (A := E) (B := ι → ℝ) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) κ q')).comp
      ((J.Jtilde q').comp (SFT.idProd (A := ι → ℝ) (B := E) (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, E) κ.symm (κ q))))))
        (a, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) κ q : E →L[ℝ] (ι → ℝ)) v) =
      ((J.Jtilde q (a, v)).1, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ι → ℝ) κ q : E →L[ℝ] (ι → ℝ)) (J.Jtilde q (a, v)).2) := fun q' hq' => by
    subst hq'
    rw [b1, one_smul, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, b3]
    exact idProd_apply _ _
  exact key _ (κ.left_inv hq.1)

theorem nonempty_nodeChart (C : SecCoord X 𝒜 h) (e : FloorNode X.B) : Nonempty (NodeChart C e) := by
  have e1 : C.κ (nodeL e) = C.Λ.ch (.inr e) := C.Λ.ch_eq (.inr e, false)
  have h1 : X.B.u (nodeL e) ∈ (C.κ (nodeL e)).source := by
    rw [e1]
    exact C.Λ.source _ (C.Λ.sub (.inr e, false) ((C.Λ.near (.inr e, false)).self_of_nhds (nodeL_notMem e)))
  obtain ⟨A, hA, h2⟩ := exists_chartJ J (e1 ▸ C.Λ.diffeo (.inr e)) h1
  exact ⟨⟨fun x => A x.2, hA.comp contDiff_snd, h2.mono fun q hq _ => hq, fun _ _ => rfl⟩⟩

/-! ## 3. The elements at the pairs -/

/-- The weights at the pair `j`. -/
def wtP (X : ChartData δ) : Pr X.B → ℕ → ℝ
  | .inl z => δ.wt (X.B.orbit z.1.1)
  | .inr _ => δ.wt none

lemma wtP_pos (X : ChartData δ) : ∀ j, 0 < wtP X j 0
  | .inl _ => δ.wt_pos _
  | .inr _ => δ.wt_pos _

lemma wtP_mono (X : ChartData δ) : ∀ j, StrictMono (wtP X j)
  | .inl _ => δ.wt_mono _
  | .inr _ => δ.wt_mono _

lemma w_pairPt (X : ChartData δ) : ∀ (j : Pr X.B) (b : Bool) (m : ℕ), (endSystem δ X.hB).w m (pairPt (j, b)) = wtP X j m
  | .inl _, false, _ => rfl
  | .inl z, true, m => (congrArg (δ.δ m).δ (X.hB.orbit_iface _ _ z.2)).symm
  | .inr e, false, m => congrArg (δ.δ m).δ ((X.hB.orbit_none _).2 (nodeL_notMem e))
  | .inr e, true, m => congrArg (δ.δ m).δ ((X.hB.orbit_none _).2 (nodeR_notMem e))

variable {C : SecCoord X 𝒜 h} (𝒵 : ∀ z, IfaceChart C z) (𝒩 : ∀ e, NodeChart C e)

/-- The parameters `v = (r, c^x, c^y, m, ϑ)` at the interface pair `z`. -/
def vIf (C : SecCoord X 𝒜 h) (z : IfacePair X.B) (p : (KSrc X 𝒜 h) 0) : ℝ × Par4 := (p.1.1 (ifaceIdx X.hB z), (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).1)

/-- The parameters `(a, w)` at the node `e`. -/
def vNd (C : SecCoord X 𝒜 h) (e : FloorNode X.B) (p : (KSrc X 𝒜 h) 0) : ℂ × (Fin (finrank ℝ E) → ℝ) :=
  (p.1.2.1 e, (toRN (finrank ℝ E)).symm (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).1.2)

/-- The neck at the interface pair `z`, with the parameters not translated. -/
abbrev IfaceChart.nk {z : IfacePair X.B} (Z : IfaceChart C z) (p₀ : Par4) : NeckData (ℝ × Par4) (Option (Fin (finrank ℝ E))) (Fin 2) := Z.c.neck Z.γ.2 Z.hA (k_ne_zero Z.P.1) Z.P.1.T p₀

/-- **The Cauchy–Riemann part at the pair `j`.** -/
def crEl : ∀ (j : Pr X.B), (KSrc X 𝒜 h) 0 → (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0
  | .inl z, p => crPart ((𝒵 z).nk 0) ((𝒵 z).c.dataAt (𝒵 z).γ.2 (𝒵 z).hA (𝒵 z).P.1.k (contDiff_phX 0)) ((𝒵 z).c.dataAt (𝒵 z).γ.2 (𝒵 z).hA (𝒵 z).P.1.k (contDiff_phY (𝒵 z).P.1.k 0)) le_rfl
      (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 (vIf C z p) (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2)
  | .inr e, p => crPart (nodeVarNeck (𝒩 e).hA 0) (nodeVarData (𝒩 e).hA 0) (nodeVarData (𝒩 e).hA 0) le_rfl (δ.wt none) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 (vNd C e p)
      (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2)

/-- **The filler at the pair `j`.** -/
def fillEl : ∀ (j : Pr X.B), (KSrc X 𝒜 h) 0 → (pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) 0
  | .inl z, p => ((𝒵 z).nk 0).fillOp (ℓ := 2) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vIf C z p) 0
      (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2)
  | .inr e, p => (nodeVarNeck (𝒩 e).hA 0).fillOp (ℓ := 2) le_rfl (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vNd C e p) 0
      (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2)

/-- **The Cauchy–Riemann section at the retracted parameter**, as a form along `ũ₀`. -/
def secK (Fc : FibreChange C) (D : X.CRData) (p : (KSrc X 𝒜 h) 0) : ((mapBundle 𝒜 h).sp 2 le_rfl) 0 := Fc.A (C.fwd (inclK (kfix C p))) (D.s (C.fwd (inclK (kfix C p))))

/-- The gluing parameter at the pair `j`. -/
abbrev aK (C : SecCoord X 𝒜 h) (j : Pr X.B) (p : (KSrc X 𝒜 h) 0) : ℂ := glE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j (readK C j p)

/-- The condition on the parameters under which the necks are defined. -/
abbrev DomK (C : SecCoord X 𝒜 h) (p : (KSrc X 𝒜 h) 0) : Prop := p ∈ kquad X 𝒜 h ∧ ∀ j, readK C j p ∈ dmE C.Λ (toRN (finrank ℝ E)) p.1.1 p.1.2.1 j

lemma IfaceChart.perOf_eq {z : IfacePair X.B} (Z : IfaceChart C z) : perOf X.B z.1.1 = Z.P.1.T := by rw [perOf, Z.orbit]; rfl

lemma IfaceChart.mem_D {z : IfacePair X.B} (Z : IfaceChart C z) {p : (KSrc X 𝒜 h) 0} (hp : DomK C p) : vIf C z p ∈ (Z.nk 0).D ∩ (Z.nk 0).C := by
  refine ⟨?_, hp.1 _⟩
  have h1 : vIf C z p ∈ corePar (perOf X.B z.1.1) := (hp.2 (.inl z)).1
  rw [Z.perOf_eq] at h1
  change cenPar 0 (vIf C z p) ∈ corePar Z.P.1.T
  rw [cenPar, zero_add]; exact h1

lemma IfaceChart.a_eq {z : IfacePair X.B} (Z : IfaceChart C z) (p : (KSrc X 𝒜 h) 0) : (Z.nk 0).a (vIf C z p) = aK C (.inl z) p := by
  change coreGl Z.P.1.T (cenPar 0 (vIf C z p)) = coreGl (perOf X.B z.1.1) (vIf C z p)
  rw [cenPar, zero_add, Z.perOf_eq]

lemma NodeChart.mem_D {e : FloorNode X.B} (Z : NodeChart C e) {p : (KSrc X 𝒜 h) 0} (hp : DomK C p) : vNd C e p ∈ (nodeVarNeck Z.hA 0).D ∩ (nodeVarNeck Z.hA 0).C :=
  ⟨mem_ball_zero_iff.2 (hp.2 (.inr e)), mem_univ _⟩

/-- **The filler is zero on the splicing core.** -/
theorem fillEl_core {p : (KSrc X 𝒜 h) 0} (hp : DomK C p) : ∀ {j : Pr X.B}, crE C.Λ (toRN (finrank ℝ E)) X.hβ p.1.1 p.1.2.1 j (readK C j p) → fillEl 𝒵 𝒩 j p = 0
  | .inl z, hc => by
    have h1 := ((𝒵 z).core p.1.1 p.1.2.1 (readK C (.inl z) p) 0 (vIf C z p) (by rw [cenPar, zero_add]; rfl) ((𝒵 z).mem_D hp).1 (hp.1 _)).1 hc
    have h2 := congrArg (unswapSc (finrank ℝ E) _ _ _ 0) h1
    have h3 := ((𝒵 z).nk 0).fillOp_projOp (ℓ := 2) (h0 := (δ.wt_pos (X.B.orbit z.1.1)).le) (hmono := δ.wt_mono _) le_rfl X.hβ ((𝒵 z).mem_D hp) 0 (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inl z) from readK C (.inl z) p).2)
    exact (congrArg (((𝒵 z).nk 0).fillOp (ℓ := 2) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vIf C z p) 0) h2.symm).trans h3
  | .inr e, hc => by
    have h1 := (C.crE_node_iff e (contDiff_nodeJ (𝒩 e).hA) (contDiff_nodeVal 0) isOpen_nodeDom (g := Prod.fst) contDiff_fst.contDiffOn (fun p hp => mem_ball_zero_iff.1 (show p.1 ∈ ball (0 : ℂ) (1 / 4) from hp))
      (v := vNd C e p) ((𝒩 e).mem_D hp).1 p.1.1 p.1.2.1 rfl (readK C (.inr e) p)).1 hc
    have h2 := congrArg (unswapSc (finrank ℝ E) _ _ _ 0) h1
    have h3 := (nodeVarNeck (𝒩 e).hA 0).fillOp_projOp (ℓ := 2) (h0 := (δ.wt_pos none).le) (hmono := δ.wt_mono _) le_rfl X.hβ ((𝒩 e).mem_D hp) 0 (unswapSc (finrank ℝ E) _ _ _ 0 (show El C.Λ (toRN (finrank ℝ E)) (.inr e) from readK C (.inr e) p).2)
    exact (congrArg ((nodeVarNeck (𝒩 e).hA 0).fillOp (ℓ := 2) le_rfl (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _) X.hβ (vNd C e p) 0) h2.symm).trans h3

/-- **The filler is zero for `s ≤ R/2 - 1`**, and everywhere if `a = 0`. -/
theorem fillEl_values {p : (KSrc X 𝒜 h) 0} (hp : DomK C p) : ∀ {j : Pr X.B} (hk : 2 ≤ 2 + 0) {g : Bool → ℝ × ℝ → SFT.Orbit.Tgt (Fin (finrank ℝ E))}, IsRep hk (fillEl 𝒵 𝒩 j p) g → ∀ (b : Bool) {y : ℝ × ℝ}, 0 < y.1 →
    (aK C j p ≠ 0 → y.1 ≤ glLength (aK C j p) / 2 - 1) → g b y = 0
  | .inl z, hk, g, hg, b, y, hy, hy' => by
    by_cases ha : aK C (.inl z) p = 0
    · have h1 : fillEl 𝒵 𝒩 (.inl z) p = 0 := ((𝒵 z).nk 0).fillOp_of_zero (ℓ := 2) le_rfl X.hβ (((𝒵 z).a_eq p).trans ha) 0 _
      rw [h1] at hg
      have h2 := hg.eq_on ((by simpa using hg.lin hg 1 : IsRep hk 0 _)) b hy
      simpa using h2
    · have ha' : ((𝒵 z).nk 0).a (vIf C z p) ≠ 0 := by rw [(𝒵 z).a_eq]; exact ha
      have h1 : fillEl 𝒵 𝒩 (.inl z) p = _ := ((𝒵 z).nk 0).fillOp_eq (ℓ := 2) le_rfl X.hβ ((𝒵 z).mem_D hp) ha' 0 _
      rw [h1] at hg
      exact wedL_values X.hβ hk _ hg b hy (by rw [(𝒵 z).a_eq]; exact hy' ha)
  | .inr e, hk, g, hg, b, y, hy, hy' => by
    by_cases ha : aK C (.inr e) p = 0
    · have h1 : fillEl 𝒵 𝒩 (.inr e) p = 0 := (nodeVarNeck (𝒩 e).hA 0).fillOp_of_zero (ℓ := 2) le_rfl X.hβ (p := vNd C e p) ha 0 _
      rw [h1] at hg
      have h2 := hg.eq_on ((by simpa using hg.lin hg 1 : IsRep hk 0 _)) b hy
      simpa using h2
    · have h1 : fillEl 𝒵 𝒩 (.inr e) p = _ := (nodeVarNeck (𝒩 e).hA 0).fillOp_eq (ℓ := 2) le_rfl X.hβ (p := vNd C e p) ((𝒩 e).mem_D hp) ha 0 _
      rw [h1] at hg
      exact wedL_values X.hβ hk _ hg b hy (hy' ha)

/-- **The filler is sc-smooth in all parameters**, `(r, a) = 0` included. -/
theorem smooth_fillEl {U : Set ((KSrc X 𝒜 h) 0)} (hU : IsScDomain (KSrc X 𝒜 h) U) (hd : ∀ p ∈ U, DomK C p) (j : Pr X.B) :
    IsScSmooth (E := KSrc X 𝒜 h) (F := pairSc 2 (wtP X j) (wtP_pos X j).le (wtP_mono X j) (Option (Fin (finrank ℝ E)))) U (fillEl 𝒵 𝒩 j) := by
  have s0 : IsScSmooth (E := KSrc X 𝒜 h) (F := PSrc X 𝒜 h) U inclK := isScSmooth_inclK.of_subset hU (subset_univ _)
  have s1 : IsScSmooth (E := KSrc X 𝒜 h) (F := Src 𝒜 h) U fun p => (inclK p).1 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc _ _).isScSmooth (isScDomain_univ _)) s0 (mapsTo_univ _ _)
  have s3 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (Fin X.B.top → ℝ)) U fun p => (inclK p).1.1 := IsScSmooth.comp hU (isScDomain_univ _) isScSmooth_srcR s1 (mapsTo_univ _ _)
  have s4 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (FloorNode X.B → ℂ)) U fun p => (inclK p).1.2.1 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.1) hU (isScDomain_univ _) isScSmooth_srcA s1 (mapsTo_univ _ _)
  have s5 : IsScSmooth (E := KSrc X 𝒜 h) (F := SecSp 𝒜 h) U fun p => (inclK p).1.2.2 := IsScSmooth.comp (f := fun p => (inclK p).1) (g := fun x : (Src 𝒜 h) 0 => x.2.2) hU (isScDomain_univ _) isScSmooth_srcS s1 (mapsTo_univ _ _)
  have s6 := C.T.smooth_rd_comp hU s5 j
  rcases j with z | e
  · have h1 := isScSmooth_coreIn C.Λ (toRN (finrank ℝ E)) z hU s3 s6
    have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const (ℝ × W4)) (WeightedOrbit.sc (kOrb C.Λ (toRN (finrank ℝ E)) z))).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
    have h3 := IsScSmooth.comp hU (isScDomain_univ _) ((sndSc (ScBanach.const (ℝ × W4)) (WeightedOrbit.sc (kOrb C.Λ (toRN (finrank ℝ E)) z))).isScSmooth (isScDomain_univ _)) h1 (mapsTo_univ _ _)
    exact isScSmooth_family_comp (α := vIf C z) hU ((𝒵 z).nk 0).isOpen_D (fun n => (((𝒵 z).nk 0).isScFam_fillOp (h0 := (δ.wt_pos (X.B.orbit z.1.1)).le) (hmono := δ.wt_mono _) le_rfl X.hβ (δ.wt_pos _) n).sandwich (ScOperator.id _) (unswapSc _ _ _ _))
      h2 h3 fun p hp => ((𝒵 z).mem_D (hd p hp)).1
  · have h1 := IsScSmooth.comp hU (isScDomain_univ _) ((fstSc (ScBanach.const (ℝ × RN (finrank ℝ E))) (orbitSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _))).isScSmooth (isScDomain_univ _)) s6 (mapsTo_univ _ _)
    have h2 := IsScSmooth.comp hU (isScDomain_univ _) ((sndSc (ScBanach.const (ℝ × RN (finrank ℝ E))) (orbitSc (finrank ℝ E) (δ.wt none) (δ.wt_pos _).le (δ.wt_mono _))).isScSmooth (isScDomain_univ _)) s6 (mapsTo_univ _ _)
    have h3 : IsScSmooth (E := KSrc X 𝒜 h) (F := ScBanach.const (ℂ × (Fin (finrank ℝ E) → ℝ))) U (vNd C e) :=
      scPair_const hU (isScSmooth_contDiff_comp hU s4 (g := fun a : FloorNode X.B → ℂ => a e) (contDiff_apply _ _ _))
        (isScSmooth_contDiff_comp hU h1 (g := fun q : ℝ × RN (finrank ℝ E) => (toRN (finrank ℝ E)).symm q.2) ((toRN (finrank ℝ E)).symm.contDiff.comp contDiff_snd))
    exact isScSmooth_family_comp (α := vNd C e) hU (nodeVarNeck (𝒩 e).hA 0).isOpen_D (fun n => ((nodeVarNeck (𝒩 e).hA 0).isScFam_fillOp (h0 := (δ.wt_pos none).le) (hmono := δ.wt_mono _) le_rfl X.hβ (δ.wt_pos _) n).sandwich (ScOperator.id _) (unswapSc _ _ _ _))
      h3 h2 fun p hp => ((𝒩 e).mem_D (hd p hp)).1

/-! ## 4. The pairs and the necks -/

/-- Every half of a pair is a side of a neck of the glued surface, with the same coordinates and the same gluing parameter. -/
theorem exists_side (j : Pr X.B) (b : Bool) : ∃ (i : (NodedSurface.sigma X.Y).nodes) (b' : Bool), (∀ z, neckPt X i b' z = pairPol X j b z) ∧ ∀ p : (KSrc X 𝒜 h) 0, hatPar (C.fwd (inclK p)).1 i = aK C j p := by
  have hm : s(pairPt (j, false), pairPt (j, true)) ∈ (NodedSurface.sigma X.Y).nodes := by
    rcases j with z | e
    exacts [z.2.1, node_mem e]
  have h1 := necks_pair X.hB X.𝓕.𝔅 ⟨_, hm⟩
  have h2 : ∃ b', (X.𝓕.𝔅.necks X.hB).pt (⟨_, hm⟩, b') = pairPt (j, b) := by
    rcases Sym2.eq_iff.1 h1 with h | h <;> cases b
    exacts [⟨true, h.1.symm⟩, ⟨false, h.2.symm⟩, ⟨false, h.1.symm⟩, ⟨true, h.2.symm⟩]
  obtain ⟨b', hb⟩ := h2
  refine ⟨⟨_, hm⟩, b', fun z => ?_, fun p => ?_⟩
  · change (NodedSurface.sigma X.Y).polar (X.𝓕.𝔅.chart ((X.𝓕.𝔅.necks X.hB).pt (⟨_, hm⟩, b'))) z = _
    rw [hb]
  · exact (pairGl_eq (C.fwd (inclK p)).1 j).symm.trans (C.T.pairGl_toG X.hβ C.M (inclK p).1 j)

/-- The values of the filled operator of the orbit do not depend on the point `p₀` at which the parameters are centred. -/
theorem IfaceChart.fillLvl_shift {z : IfacePair X.B} (Z : IfaceChart C z) {p₀ : Par4} {v v' : ℝ × Par4} (hv : cenPar p₀ v = cenPar 0 v') (x : (pairSc 3 (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _).le (δ.wt_mono _) (Option (Fin (finrank ℝ E)))) 0) :
    fillLvl (Z.nk p₀) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX p₀)) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phY Z.P.1.k p₀)) (ℓ := 2) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 v x =
      fillLvl (Z.nk 0) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phX 0)) (Z.c.dataAt Z.γ.2 Z.hA Z.P.1.k (contDiff_phY Z.P.1.k 0)) (ℓ := 2) le_rfl (δ.wt (X.B.orbit z.1.1)) (δ.wt_pos _) (δ.wt_mono _) X.hβ 0 v' x := by
  have e0 : p₀ + v.2 = 0 + v'.2 := congrArg Prod.snd hv
  have e1 : phX p₀ v = phX 0 v' := by rw [phX, phX, e0]
  have e2 : ∀ k : ℤ, phY k p₀ v = phY k 0 v' := fun k => by rw [phY, phY, e0]
  apply fillLvl_congr
  · exact congrArg (coreGl Z.P.1.T) hv
  · intro u; rfl
  · intro t; exact congrArg (fun m => Z.c.hat (Z.P.1.k * t + m)) e1
  · intro u; rfl
  · intro t; exact congrArg (fun m => Z.c.hat (Z.P.1.k * t + m)) (e2 _)
  all_goals intro j i t
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).J j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) e1
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).J j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) (e2 _)
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).S j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) e1
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).S j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) (e2 _)
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).X j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) e1
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).X j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) (e2 _)
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).Y j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) e1
  · exact congrArg (fun m => (Z.c.loops Z.γ.2 Z.hA Z.P.1.k).Y j i (((Z.P.1.k : ℕ) : ℤ) * t + m)) (e2 _)

end SFT.Filler
