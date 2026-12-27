import SFT.Orientation.NeckNear
import SFT.Orientation.NeckLoopEq
import SFT.Orientation.NeckFit

/-!
# The fitted frames and the trivializations at the ends of a neck

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §10.1 and §18.3; Hofer–Wysocki–Zehnder, *Applications of Polyfold Theory I*, §4.4.

The operator in a neck of a glued surface is written in a chart of `Q` near the periodic orbit or near the image of the node (`NeckTriv`, `Matched`), the operator of the model in a frame along the asymptotic loop.

* `finrank_eq_of_neckTriv`: the two descriptions have the same dimension; so the frame of a neck is an isomorphism, `Frame.right`.
* `lim_read`: the reading of a frame in the chart converges at the end to `Λ_{q(t)} ∘ G(t)`, `q` the asymptotic loop.
* **`readLim_orbit`**: `ReadLim` for the frames of `exists_pairFrame_fit` at a pair of an interface.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open SFT.Fredholm (Ambient IsSymm IsLoopSmooth kerLoops SumV sumCS SmLoop sumSmLoop)

local notation "S¹" => AddCircle (1 : ℝ)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle SFT.Glue

/-! ## 1. The dimension -/

section Dim

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {δ : ℕ → ℝ} {𝓔 : PairEnds W δ} {ι : Type} [Fintype ι] (𝒯 : NeckTriv B A 𝓔 ι)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

include 𝒯 in
theorem finrank_eq_of_neckTriv {J₀ : ComplexStr V} (T : PairFrame B A J₀ (𝓔.x true) (𝓔.x false) (𝓔.φ true) (𝓔.φ false)) : finrank ℝ V = Fintype.card (Option ι) := by
  obtain ⟨s, hs⟩ := T.Φ₁.exists_ge (T.Φ₁.isOpen.mem_nhds T.nhd₁)
  set p : ℝ × ℝ := (max s ((𝒯.T true).s₀ + 1), 0) with hp
  obtain ⟨-, a2, a3⟩ := hs p (le_max_left _ _)
  set y := X.polar T.Φ₁.φ p with hy
  have e : y = X.polar (𝓔.φ true) (p.1, p.2 + T.ϑ₁) := by rw [hy, T.chart₁, polar_rotChart]
  have h0 : (𝒯.T true).s₀ < p.1 := (lt_add_one _).trans_le (le_max_right _ _)
  have b1 : ∀ v, (𝒯.T true).L y ((𝒯.T true).L' y v) = v := by rw [e]; exact (𝒯.T true).L_L' (p.1, p.2 + T.ϑ₁) h0
  have b2 : ∀ v, (𝒯.T true).L' y ((𝒯.T true).L y v) = B.P y v := by rw [e]; exact (𝒯.T true).L'_L (p.1, p.2 + T.ϑ₁) h0
  let f : V →ₗ[ℝ] (ℝ × (ι → ℝ)) := ((𝒯.T true).L y ∘L T.Φ₁.Λ y : V →L[ℝ] SFT.Orbit.Tgt ι).toLinearMap
  have hf : Bijective f := by
    constructor
    · refine (injective_iff_map_eq_zero f).2 fun v hv => ?_
      have h1 : B.P y (T.Φ₁.Λ y v) = 0 := by rw [← b2]; exact (congrArg ((𝒯.T true).L' y) hv).trans (map_zero _)
      rw [← T.Φ₁.proj y a2 a3, T.Φ₁.inv y a2 a3] at h1
      rw [← T.Φ₁.inv y a2 a3 v, h1, map_zero]
    · intro w
      refine ⟨T.Φ₁.Λ' y ((𝒯.T true).L' y w), ?_⟩
      change (𝒯.T true).L y (T.Φ₁.Λ y (T.Φ₁.Λ' y ((𝒯.T true).L' y w))) = w
      rw [T.Φ₁.proj y a2 a3, ← b2, b1, b1]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, finrank_prod, finrank_self, finrank_fintype_fun_eq_card, Fintype.card_option, add_comm]

/-- **A frame of a space of the same dimension is an isomorphism.** -/
theorem frame_right (h : finrank ℝ V = Fintype.card (Option ι)) (F₀ : SFT.Fredholm.Frame V (Option ι)) (t : ℝ) (w : Option ι → ℝ) : F₀.G t (F₀.L t w) = w := by
  have hi : Injective (F₀.G t).toLinearMap := fun v v' e => by rw [← F₀.left t v, ← F₀.left t v']; exact congrArg _ e
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [h, finrank_fintype_fun_eq_card])).1 hi w
  exact congrArg _ (F₀.left t v)

end Dim

/-! ## 2. The frame at a node -/

section Node

open SFT.Orbit (vecE)
open SFT.Filler (LoopReading)

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {ι : Type} [Fintype ι] [DecidableEq ι]
  {J : P × (ι → ℝ) → SFT.Orbit.Tgt ι →L[ℝ] SFT.Orbit.Tgt ι} (hJ : ContDiff ℝ ∞ J) {b : P → ι → ℝ} (hb : ContDiff ℝ ∞ b)
  {a : P → ℂ} {O : Set P} (hO : IsOpen O) (ha : ContDiffOn ℝ ∞ a O) (ha4 : ∀ p ∈ O, ‖a p‖ < 1 / 4)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The reading of the loops at a node in a given constant frame** `G : V ≅ ℝ × ℝ^ι`; every rotation is admitted. -/
theorem exists_loopReading_const (p : P) (J₀ : ComplexStr V) (G : V ≃L[ℝ] SFT.Orbit.Tgt ι) (ϑ : ℝ) :
    ∃ 𝔏 : LoopReading (Node.neck hJ hb hO ha ha4) p J₀ (zeroLoop V) ϑ, ∀ t v, vecE ι (𝔏.F.G t v) = G v := by
  let G' : V ≃L[ℝ] (Option ι → ℝ) := G.trans (vecE ι).symm
  obtain ⟨F, hF⟩ := Fredholm.exists_frame (V := V) (ι := Option ι) (G := fun _ => (G' : V →L[ℝ] (Option ι → ℝ))) contDiff_const (fun _ => rfl)
    fun _ => G'.injective
  let e : Basis (Option ι) ℝ (kerLoops J₀ 0) := ((Pi.basisFun ℝ (Option ι)).map G'.symm.toLinearEquiv).map (Node.constLoops J₀)
  have he : ∀ j (x : S¹), (e j : C(S¹, V)) x = G'.symm (Pi.single j 1) := fun j x => by
    change ((Node.constLoops J₀) (G'.symm (Pi.basisFun ℝ (Option ι) j)) : C(S¹, V)) x = _
    rw [Node.constLoops_apply, Pi.basisFun_apply]
  have hGa : ∀ t v, F.G t v = G' v := fun t v => by rw [hF]; rfl
  refine ⟨{ F := F, e := e, span := fun a => ⟨e.repr a, (e.sum_repr a).symm⟩, X_eq := fun t c => ?_, dual := fun i j => ?_ }, fun t v => ?_⟩
  · rw [hGa, map_sum]
    funext i
    have h3 : ∀ j, G' (c j • (e j : C(S¹, V)) ((t + ϑ : ℝ) : S¹)) = c j • Pi.single j (1 : ℝ) := fun j => by
      rw [he, map_smul, ContinuousLinearEquiv.apply_symm_apply]
    simp only [h3]
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (1 : Matrix (Option ι) (Option ι) ℝ) i j * c j = c j * (Pi.single j (1 : ℝ) : Option ι → ℝ) i
    rw [mul_comm, Matrix.one_apply, Pi.single_apply]
  · have h : ∑ l, (1 : Matrix (Option ι) (Option ι) ℝ) i l * (1 : Matrix (Option ι) (Option ι) ℝ) l j = if i = j then 1 else 0 := by
      rw [← Matrix.mul_apply, one_mul, Matrix.one_apply]
    change ∫ t in Ioc (0 : ℝ) 1, ∑ l, (1 : Matrix (Option ι) (Option ι) ℝ) i l * (1 : Matrix (Option ι) (Option ι) ℝ) l j = _
    rw [h]; simp
  · change vecE ι (F.G t v) = G v
    rw [hGa]; exact ContinuousLinearEquiv.apply_symm_apply _ _

end Node

end SFT.Orientation

/-! ## 3. The limit of the reading -/

namespace SFT.Filler

open SFT SFT.Orientation BuildingData BuildingDisks NodedSurface EndSystem EndBundle ChartData SecCoord RetractBundle SFT.Glue
open SFT.Orbit (vecE)
open SFT.Filler (LoopReading)
open SFT.Fredholm (OrbitChart)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}

attribute [local instance] fintypeFreeX

variable {X : ChartData δ} {𝒜 : Ambient J (emC X.L)} {h : (endSystem δ X.hB).IsSmoothCylMap J.Jtilde X.B.a X.B.u} (C : SecCoord X 𝒜 h)

section Read

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The limit of the reading** of a frame `Φ` at a point of the pair `j`. -/
theorem lim_read {j : Pr X.B} {𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X j) (Fin (finrank ℝ E))} (hM : Matched C j 𝒯) (b : Bool) {Φ : (mapBundle 𝒜 h.free).Frame V (mapTerm 𝒜 X.B.a X.B.u)} (hU : Φ.x ∈ Φ.U)
    {ϑ : ℝ} (hφ : Φ.φ = rotChart ϑ ((pairEnds X j).φ b)) {K₀ : ℝ → (ℝ × (Fin X.N → ℝ)) →L[ℝ] (ℝ × (Fin X.N → ℝ))} {G₀ L₀} (hG : LimAt Φ K₀ G₀ L₀) {q : ℝ → Q} (hq : Continuous q) (hq1 : ∀ t, q (t + 1) = q t)
    (hu : UL (fun p => emC X.L (X.B.u ((NodedSurface.sigma X.Y).polar Φ.φ p))) fun t => emC X.L (q t)) :
    UL (fun p => (𝒯.T b).L ((NodedSurface.sigma X.Y).polar Φ.φ p) ∘L Φ.Λ ((NodedSurface.sigma X.Y).polar Φ.φ p)) fun t => (SFT.idProd (C.Λ.Θ j (emC X.L (q t))) : ℝ × (Fin X.N → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) ∘L G₀ t := by
  obtain ⟨S, hS⟩ := hM
  obtain ⟨s, hs⟩ := Φ.exists_ge (Φ.isOpen.mem_nhds hU)
  have cq : Continuous fun t => emC X.L (q t) := 𝒜.emb.contMDiff.continuous.comp hq
  have h1 := hu.prod hG.lim_G
  have cΘ : Continuous fun x => (SFT.idProd (C.Λ.Θ j x) : ℝ × (Fin X.N → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) := (contDiff_iff_contDiffAt.2 fun _ => contDiffAt_idProd (C.Λ.smooth_Θ j).contDiffAt).continuous
  have h2 := h1.comp (cq.prodMk hG.cont_G) (fun t => by rw [hq1, hG.per_G]) (q := fun x : (Fin X.N → ℝ) × (V →L[ℝ] ℝ × (Fin X.N → ℝ)) => (SFT.idProd (C.Λ.Θ j x.1) : ℝ × (Fin X.N → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) ∘L x.2)
    ((cΘ.comp continuous_fst).clm_comp continuous_snd)
  refine h2.congr (s₀ := max s (S + 1)) fun p hp => ?_
  obtain ⟨-, a2, a3⟩ := hs p ((le_max_left _ _).trans hp)
  have hp' : S < p.1 := (lt_add_one _).trans_le ((le_max_right _ _).trans hp)
  have e : (NodedSurface.sigma X.Y).polar Φ.φ p = polP X j (!b) (p.1, p.2 + ϑ) := by rw [hφ, polar_rotChart]; rfl
  refine ContinuousLinearMap.ext fun v => ?_
  have h3 : (mapBundle 𝒜 h.free).P ((NodedSurface.sigma X.Y).polar Φ.φ p) (Φ.Λ ((NodedSurface.sigma X.Y).polar Φ.φ p) v) = Φ.Λ ((NodedSurface.sigma X.Y).polar Φ.φ p) v := by rw [← Φ.proj _ a2 a3, Φ.inv _ a2 a3]
  have h4 : Φ.Λ ((NodedSurface.sigma X.Y).polar Φ.φ p) v ∈ (mapBundle 𝒜 h.free).fib ((NodedSurface.sigma X.Y).polar Φ.φ p) := (EndSystem.EndBundle.mem_fib _ a3).2 h3
  obtain ⟨w, hw⟩ := (mem_fib_mapBundle 𝒜 h.free a3 _).1 h4
  change SFT.idProd (C.Λ.Θ j (emC X.L (X.B.u ((NodedSurface.sigma X.Y).polar Φ.φ p)))) (Φ.Λ ((NodedSurface.sigma X.Y).polar Φ.φ p) v) = (𝒯.T b).L ((NodedSurface.sigma X.Y).polar Φ.φ p) (Φ.Λ ((NodedSurface.sigma X.Y).polar Φ.φ p) v)
  rw [hw, e]
  exact (hS b (p.1, p.2 + ϑ) hp' w.1 w.2).symm

end Read

/-! ## 4. The pairs of an interface -/

/-- **`ReadLim` at a pair of an interface**, for frames with the rotations and the limit of `exists_pairFrame_fit` and for the frame `G(t)` of the orbit in the chart `c`. -/
theorem readLim_orbit (hB : ∀ m, X.B.IsBuilding (2 + m + 1) (δ.δ m).δ) (z : IfacePair X.B) {P : orbits H} (hP : X.B.orbit z.1.1 = some P) {ψ : SpecialCoord J (stdCS (n - 1))} (hF : ψ.IsFor P.1) {γ : EmbeddedLoop E Q} (hψ : ψ.loop = γ.1) (hγ : X.L.γ z.1.1 = γ.1)
    {𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X (.inl z)) (Fin (finrank ℝ E))} (hM : Matched C (.inl z) 𝒯) (c : OrbitChart E ψ.loop (Fin (finrank ℝ E))) (hc : ⇑(C.κ z.1.1) = c.Φ)
    (T : PairFrame (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (sumCS (stdCS (n - 1))) ((pairEnds X (.inl z)).x true) ((pairEnds X (.inl z)).x false) ((pairEnds X (.inl z)).φ true) ((pairEnds X (.inl z)).φ false))
    (t1 : T.ϑ₁ = -(((ZSp.par X.v₀).1 z).2.2.1 / P.1.k)) (t2 : T.ϑ₂ = ((ZSp.par X.v₀).1 z).2.2.1 / P.1.k + ((ZSp.par X.v₀).1 z).2.2.2) (t3 : T.G = fun t => oG 𝒜 P.1 ψ (P.1.k * t))
    {G : SFT.Fredholm.Frame (SumV (GWMemoir.StdE (n - 1))) (Option (Fin (finrank ℝ E)))} (hG : G.G = c.frameK P.1) : ReadLim 𝒯 T G := by
  obtain ⟨𝒪, ⟨h1, ex, eP, eψ⟩, ⟨h2, ey, eP', eψ'⟩⟩ := exists_orbitData_fit hB z hP hγ hψ
  have key : ∀ t : ℝ, (SFT.idProd (C.Λ.Θ (.inl z) (emC X.L (ψ.loop ((P.1.k * t : ℝ) : S¹)))) : ℝ × (Fin X.N → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) ∘L oG 𝒜 P.1 ψ (P.1.k * t) =
      (vecE (Fin (finrank ℝ E)) : (Option (Fin (finrank ℝ E)) → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) ∘L G.G t := fun t => ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.comp_apply, frameK_of_oG 𝒜 P.2 hF c t, hG]
    · rfl
    · intro a w
      rw [SFT.idProd_apply, C.Λ.Θ_tan _ _ (by rw [hψ, ← hγ]; exact C.Λ.loop z _), ← C.Λ.ch_eq (.inl z, false), ← hc]
      rfl
  have cq : ∀ r : ℝ, Continuous fun t : ℝ => ψ.loop ((r * t : ℝ) : S¹) := fun r => by rw [hψ]; exact γ.2.smooth.continuous.comp (continuous_const.mul continuous_id)
  have pq : ∀ t : ℝ, ψ.loop ((P.1.k * (t + 1) : ℝ) : S¹) = ψ.loop ((P.1.k * t : ℝ) : S¹) := fun t => by
    congr 1
    rw [mul_add, mul_one, AddCircle.coe_add]
    have := AddCircle.coe_period (1 : ℝ)
    rw [show ((P.1.k : ℝ) : S¹) = ((P.1.k • (1 : ℝ) : ℝ) : S¹) by rw [nsmul_eq_mul, mul_one], AddCircle.coe_nsmul, this, smul_zero, add_zero]
  refine ⟨frame_right (finrank_eq_of_neckTriv 𝒯 T) G, ?_, ?_⟩
  · have u1 := 𝒪.ul_loop 𝒜 h ⟨z.1.1, (iface_punct z).1⟩
    have := lim_read C hM true T.nhd₁ T.chart₁ T.lim₁ (q := fun t => ψ.loop ((P.1.k * t : ℝ) : S¹)) (cq _) pq (by
      have e : T.Φ₁.φ = 𝒪.φ ⟨z.1.1, (iface_punct z).1⟩ := by rw [T.chart₁, t1, h1]; rfl
      rw [e]
      convert u1 using 5
      · exact eψ.symm
      · rw [OrbitData.sk, ex, eP, one_mul])
    convert this using 2
    rw [t3]; exact (key _).symm
  · have u1 := 𝒪.ul_loop 𝒜 h ⟨z.1.2, (iface_punct z).2⟩
    have := lim_read C hM false T.nhd₂ T.chart₂ T.lim₂ (q := fun t => ψ.loop ((P.1.k * (-t) : ℝ) : S¹)) ((cq _).comp continuous_neg) (fun t => by
      rw [show -(t + 1) = -t - 1 by ring, ← pq (-t - 1), sub_add_cancel]) (by
      have e : T.Φ₂.φ = 𝒪.φ ⟨z.1.2, (iface_punct z).2⟩ := by rw [T.chart₂, t2, h2]; rfl
      rw [e]
      convert u1 using 5
      · exact eψ'.symm
      · rw [OrbitData.sk, ey, eP']; ring)
    convert this using 2
    rw [t3]; exact (key _).symm

/-! ## 5. The nodal pairs inside a floor -/

/-- The frame `g` of the bundle at the node, read in the chart. -/
def nodeRead (e : FloorNode X.B) {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : V →L[ℝ] ℝ × (Fin X.N → ℝ)) : V →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E)) :=
  (SFT.idProd (C.Λ.Θ (.inr e) (emC X.L (X.B.u (nodeL e)))) : ℝ × (Fin X.N → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) ∘L g

/-- **`ReadLim` at a nodal pair**, for a constant limit `g` and for the constant frame `nodeRead C e g`. -/
theorem readLim_node (hl : ∀ m, (bld X.hB).IsLevel δ m) (e : FloorNode X.B) {𝒯 : NeckTriv (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) (pairEnds X (.inr e)) (Fin (finrank ℝ E))} (hM : Matched C (.inr e) 𝒯)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V}
    (T : PairFrame (mapBundle 𝒜 h.free) (mapTerm 𝒜 X.B.a X.B.u) J₀ ((pairEnds X (.inr e)).x true) ((pairEnds X (.inr e)).x false) ((pairEnds X (.inr e)).φ true) ((pairEnds X (.inr e)).φ false))
    {g : V →L[ℝ] ℝ × (Fin X.N → ℝ)} (t3 : T.G = fun _ => g) {G : SFT.Fredholm.Frame V (Option (Fin (finrank ℝ E)))} (hG : ∀ t v, vecE (Fin (finrank ℝ E)) (G.G t v) = nodeRead C e g v) : ReadLim 𝒯 T G := by
  have hD : s(nodeL e, nodeR e) ∈ (endSystem δ X.hB).D := by rw [node_mk]; exact e.2
  have hu : X.B.u (nodeL e) = X.B.u (nodeR e) := h.pair _ _ hD
  have hn := isNode_nodeL e
  have c1 : CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (nodeL e) (rotChart T.ϑ₁ (X.𝓕.𝔅.chart (nodeL e))) 0 (X.B.a (nodeL e)) fun _ => X.B.u (nodeL e) :=
    BuildingData.IsBuilding.nodeEndAt_chart hl X.hB.finite_punct hn (nodeL_notMem e) (isHolChart_rotChart (chart_hol _) _)
  have c2 : CylEndAt (endSystem δ X.hB) J.Jtilde X.B.a X.B.u (nodeR e) (rotChart T.ϑ₂ (X.𝓕.𝔅.chart (nodeR e))) 0 (X.B.a (nodeR e)) fun _ => X.B.u (nodeR e) :=
    BuildingData.IsBuilding.nodeEndAt_chart hl X.hB.finite_punct ⟨Sym2.eq_swap ▸ hn.1, hn.2.symm⟩ (nodeR_notMem e) (isHolChart_rotChart (chart_hol _) _)
  have key : ∀ t, nodeRead C e g = (vecE (Fin (finrank ℝ E)) : (Option (Fin (finrank ℝ E)) → ℝ) →L[ℝ] SFT.Orbit.Tgt (Fin (finrank ℝ E))) ∘L G.G t := fun t => ContinuousLinearMap.ext fun v => (hG t v).symm
  refine ⟨frame_right (finrank_eq_of_neckTriv 𝒯 T) G, ?_, ?_⟩
  · have := lim_read C hM true T.nhd₁ T.chart₁ T.lim₁ (q := fun _ => X.B.u (nodeL e)) continuous_const (fun _ => rfl) (by rw [T.chart₁]; exact ul_end 𝒜 h c1)
    convert this using 2 with t
    rw [t3]; exact (key t).symm
  · have := lim_read C hM false T.nhd₂ T.chart₂ T.lim₂ (q := fun _ => X.B.u (nodeL e)) continuous_const (fun _ => rfl) (by rw [T.chart₂, hu]; exact ul_end 𝒜 h c2)
    convert this using 2 with t
    rw [t3]; exact (key (-t)).symm

end SFT.Filler
