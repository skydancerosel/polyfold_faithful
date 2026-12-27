import SFT.Orientation.CylinderFrames
import SFT.Orientation.CylinderUnit
import SFT.Orientation.ChartIndep

/-!
# The orientation `mapOr` of a trivial cylinder

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Bourgeois–Mohnke, *Coherent orientations in symplectic field theory*.

* `NodedSurface.IsCylCoord.expChart`: the coordinates `φ`, `1/φ` of a cylinder, multiplied by `e^{2π(c + iϑ)}` and `e^{-2π(c + iϑ)}`.
* `OrbitEndAt.of_exact`: a map which is equal to the cylinder over an orbit in a coordinate has an end at this orbit.
* **`exists_isCylinder_of_coord`**, **`OrbitData.exists_isCylinder`**: a map which is `(T s + c, γ(k t))` in the coordinates of a cylinder satisfies `OrbitData.IsCylinder` for suitable coordinates, for any given trivialization along the orbit.
* **`OrbitData.IsCylinder.exists_mapOr`**: in the coordinates of the cylinder the orientation `mapOr` for the order (positive puncture, negative puncture), together with the complex orientation of the constants which are opposite at the two ends, is `1 ⊗ 1*`.
* **`exists_mapOr_eq_isCylinder`**: for a good orbit `mapOr` is the same for all coordinates at the two punctures, so one can pass to the coordinates of the cylinder.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold Polyfold.CylinderSobolev
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop kerLoops)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

/-! ## 1. Coordinates -/

lemma expChart_target_univ {X : NodedSurface} {φ : OpenPartialHomeomorph X.S ℂ} (h : φ.target = univ) (c ϑ : ℝ) : (expChart c ϑ φ).target = univ := eq_univ_of_forall fun w => by
  change (((Units.mk0 (cylNum c ϑ) (cylNum_ne c ϑ))⁻¹ : ℂˣ) : ℂ) * w ∈ φ.target
  rw [h]; exact mem_univ _

/-- **The coordinates `μ φ`, `μ⁻¹ φ'` of a cylinder**, `μ = e^{2π(c + iϑ)}`. -/
theorem NodedSurface.IsCylCoord.expChart {X : NodedSurface} {z z' : X.S} {φ φ' : OpenPartialHomeomorph X.S ℂ} (h : X.IsCylCoord z z' φ φ') (c ϑ : ℝ) : X.IsCylCoord z z' (expChart c ϑ φ) (Orientation.expChart (-c) (-ϑ) φ') where
  pos := isHolChart_expChart h.pos c ϑ
  neg := isHolChart_expChart h.neg _ _
  target := expChart_target_univ h.target _ _
  target' := expChart_target_univ h.target' _ _
  source := h.source
  inv w hw := by
    change φ'.symm (((Units.mk0 (cylNum (-c) (-ϑ)) (cylNum_ne _ _))⁻¹ : ℂˣ) * w) = φ.symm (((Units.mk0 (cylNum c ϑ) (cylNum_ne c ϑ))⁻¹ : ℂˣ) * w⁻¹)
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    change φ'.symm ((cylNum (-c) (-ϑ))⁻¹ * w) = φ.symm ((cylNum c ϑ)⁻¹ * w⁻¹)
    have e : (cylNum (-c) (-ϑ))⁻¹ = cylNum c ϑ := by
      rw [cylNum, cylNum, ← Complex.exp_neg]; congr 1; push_cast; ring
    rw [h.inv _ (mul_ne_zero (inv_ne_zero (cylNum_ne _ _)) hw), e, mul_inv]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X : NodedSurface} {W : EndSystem X} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {a : X.S → ℝ} {u : X.S → Q}

/-- **A map which is equal to the cylinder over an orbit in a coordinate at `x`** has an end at this orbit. -/
theorem OrbitEndAt.of_exact {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} {ε c : ℝ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (hε : IsEndSign ε) (hP : IsReebOrbit H P) (hγ : γ ∈ P.reps) (ha : ∀ m, IsAdmissibleWeight J P (W.w m x)) (hφ : X.IsHolChart φ x)
    (h1 : ∀ q, a (X.polar φ q) = ε * P.T * q.1 + c) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 ((ε * P.k * q.2 : ℝ) : S¹)) : OrbitEndAt W J a u x φ ε c P γ := by
  have key : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) ∧ (∀ t : ℝ, γ.1 ((ε * P.k * (t + 1) : ℝ) : S¹) = γ.1 ((ε * P.k * t : ℝ) : S¹)) ∧
      ∀ t, ((ε * P.T, 0) : ℝ × E) + J.Jtilde (γ.1 ((ε * P.k * t : ℝ) : S¹)) (0, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ.1 ((ε * P.k * t : ℝ) : S¹)) t : ℝ →L[ℝ] E) 1) = 0 := by
    rcases hε with rfl | rfl
    · have h := cyl_end_pos (J := J) (δ := fun m => W.w m x) (h0 := W.w_pos 0 x) (hmono := W.mono x) (hlt := fun m => W.lt m x) hP hγ
      exact ⟨h.smooth, h.per, h.eq⟩
    · have h := cyl_end_neg (J := J) (δ := fun m => W.w m x) (h0 := W.w_pos 0 x) (hmono := W.mono x) (hlt := fun m => W.lt m x) hP hγ
      exact ⟨h.smooth, h.per, h.eq⟩
  refine ⟨hε, hP, hγ, ha, hφ, key.1, key.2.1, key.2.2, fun k m => ?_, fun f _ k m => ?_⟩
  · simp only [h1, sub_self]; exact EndSystem.p1WiEnd_zero (W.w_nonneg m x)
  · simp only [h2, sub_self]; exact EndSystem.p1WiEnd_zero (W.w_nonneg m x)

/-! ## 2. The coordinates of a cylinder -/

open Classical in
/-- **Every map which is a trivial cylinder in coordinates `φ`, `1/φ`** satisfies `OrbitData.IsCylinder`, with any given trivialization `ψ` along the orbit. The coordinates are rotated so that the parametrization of the orbit is the one of `ψ`. -/
theorem exists_isCylinder_of_coord {p n' : W.Γ} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hconn : connectedComponent p.1 = univ) (hc : X.IsCylCoord p.1 n'.1 φ φ') (hpts : ∀ y ∈ W.pts, y = p.1 ∨ y = n'.1) (hne : p ≠ n') {P : PeriodicOrbit E Q} (hP : IsReebOrbit H P) {γ : EmbeddedLoop E Q}
    (hγ : γ ∈ P.reps) {c : ℝ} (h1 : ∀ q, a (X.polar φ q) = P.T * q.1 + c) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 ((P.k * q.2 : ℝ) : S¹)) (hw : ∀ m, W.w m p.1 = W.w m n'.1) (ha : ∀ m, IsAdmissibleWeight J P (W.w m p.1))
    {ψ : SpecialCoord J (stdCS (n - 1))} (hψ : ψ.IsFor P) : ∃ 𝒪 : OrbitData W J a u, 𝒪.IsCylinder p n' ∧ (∀ x, 𝒪.P x = P) ∧ ∀ x, 𝒪.ψ x = ψ := by
  obtain ⟨γ₁, hγ₁, hψ₁⟩ := hψ
  obtain ⟨t, ht⟩ := (P.mem_reps_iff hγ).1 hγ₁
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hk : (P.k : ℝ) ≠ 0 := P.k_pos.ne'
  have hc₁ := hc.expChart 0 (t / P.k)
  have a1 : ∀ q, a (X.polar (expChart 0 (t / P.k) φ) q) = P.T * q.1 + c := fun q => by rw [polar_expChart, h1, add_zero]
  have u1 : ∀ q : ℝ × ℝ, u (X.polar (expChart 0 (t / P.k) φ) q) = γ₁.1 ((P.k * q.2 : ℝ) : S¹) := fun q => by
    rw [polar_expChart, h2, ht]
    congr 1
    rw [show (P.k * (q.2 + t / P.k) : ℝ) = P.k * q.2 + t by field_simp]
    rfl
  have hall : ∀ x : W.Γ, x = p ∨ x = n' := fun x => (hpts x.1 (Or.inl x.2)).imp Subtype.ext Subtype.ext
  let φ₁ : W.Γ → OpenPartialHomeomorph X.S ℂ := fun x => if x = p then expChart 0 (t / P.k) φ else expChart (-0) (-(t / P.k)) φ'
  let ε₁ : W.Γ → ℝ := fun x => if x = p then 1 else -1
  have e1 : φ₁ p = expChart 0 (t / P.k) φ := if_pos rfl
  have e2 : φ₁ n' = expChart (-0) (-(t / P.k)) φ' := if_neg hne.symm
  have s1 : ε₁ p = 1 := if_pos rfl
  have s2 : ε₁ n' = -1 := if_neg hne.symm
  have key : ∀ x : W.Γ, OrbitEndAt W J a u x.1 (φ₁ x) (ε₁ x) c P γ₁ := fun x => by
    rcases hall x with rfl | rfl
    · rw [e1, s1]
      exact OrbitEndAt.of_exact (Or.inl rfl) hP hγ₁ ha hc₁.pos (fun q => by rw [a1, one_mul]) fun q => by rw [u1, one_mul]
    · rw [e2, s2]
      refine OrbitEndAt.of_exact (Or.inr rfl) hP hγ₁ (fun m => hw m ▸ ha m) hc₁.neg (fun q => ?_) fun q => ?_
      · rw [hc₁.polar_neg, a1, Prod.fst_neg]; ring
      · rw [hc₁.polar_neg, u1, Prod.snd_neg, show (P.k * -q.2 : ℝ) = -1 * P.k * q.2 by ring]
  refine ⟨⟨φ₁, ε₁, fun _ => c, fun _ => P, fun _ => γ₁, key, fun _ => ψ, fun _ => hψ₁⟩, {
    conn := hconn
    coord := by change X.IsCylCoord p.1 n'.1 (φ₁ p) (φ₁ n'); rw [e1, e2]; exact hc₁
    pts := hpts
    pos := s1
    neg := s2
    P_eq := rfl
    ψ_eq := rfl
    a_eq := fun q => by change a (X.polar (φ₁ p) q) = _; rw [e1]; exact a1 q
    u_eq := fun q => by change u (X.polar (φ₁ p) q) = _; rw [e1]; exact u1 q
    w_eq := hw }, fun _ => rfl, fun _ => rfl⟩

/-- **The coordinates of a trivial cylinder, from any data at the punctures.** Let `𝒪` be data which use `𝔉`, and let the map be `(T s + c, γ(k t))` in the coordinates `φ`, `1/φ`. Then there are data `𝒪'` which use `𝔉`, with `𝒪'.IsCylinder`. -/
theorem OrbitData.exists_isCylinder {𝒪 : OrbitData W J a u} {d : WeightSelector J} {k m : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) {p n' : W.Γ} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hconn : connectedComponent p.1 = univ) (hc : X.IsCylCoord p.1 n'.1 φ φ')
    (hpts : ∀ y ∈ W.pts, y = p.1 ∨ y = n'.1) (hne : p ≠ n') {γ : EmbeddedLoop E Q} (hγ : γ ∈ (𝒪.P p).reps) {c : ℝ} (h1 : ∀ q, a (X.polar φ q) = (𝒪.P p).T * q.1 + c) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 (((𝒪.P p).k * q.2 : ℝ) : S¹)) (hw : ∀ m, W.w m p.1 = W.w m n'.1) :
    ∃ 𝒪' : OrbitData W J a u, 𝒪'.IsCylinder p n' ∧ 𝒪'.Uses 𝔉 m ∧ 𝒪'.P = 𝒪.P := by
  obtain ⟨𝒪', hC, hP, hψ⟩ := exists_isCylinder_of_coord hconn hc hpts hne (𝒪.end_ p).reeb hγ h1 h2 hw (𝒪.end_ p).adm (𝔉.isFor (𝒪.at_ p))
  have e : ∀ x, 𝒪'.at_ x = 𝒪.at_ p := fun x => Subtype.ext (hP x)
  refine ⟨𝒪', hC, ⟨fun x => by rw [hψ, e], fun x => ?_⟩, OrbitData.P_eq 𝒪 𝒪'⟩
  rw [e, hU.w_eq p]
  rcases hC.all x with rfl | rfl
  · rfl
  · exact hw m

/-! ## 3. The orientation -/

section Ends

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {J₀ : ComplexStr V} {S S' : SmLoop V} {d d' : ℝ} {k : ℕ}

/-- `o ↦ o_ℂ ⊕ o` for equal loops and equal weights. -/
theorem sumOr_endCast (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₀ S' d') (a' : CapGap (sumCS J₀) (sumSmLoop S) d) (b' : CapGap (sumCS J₀) (sumSmLoop S') d') (hS : S = S') (hd : d = d') (o : Or (capF a k)) :
    sumOr hk b b' (endCast a b rfl hS hd o) = endCast a' b' rfl (congrArg sumSmLoop hS) hd (sumOr hk a a' o) := by
  subst hS hd; rfl

/-- The orientation at a negative end for equal loops and equal weights. -/
theorem negEnd_endCast (hk : 2 ≤ k) (a : CapGap J₀ S d) (an : CapGap J₀ S.neg d) (z : CapGap J₀ (Mdl.zeroLoop V) d) (h : ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S.1), d < |μ|) (an'' : CapGap (sumCS J₀) (sumSmLoop S.neg) d) (an' : CapGap (sumCS J₀) (sumSmLoop S).neg d)
    (b : CapGap J₀ S' d') (bn : CapGap J₀ S'.neg d') (z' : CapGap J₀ (Mdl.zeroLoop V) d') (h' : ∀ μ ∈ specSet (SFT.Fredholm.asymOp J₀ S'.1), d' < |μ|) (bn'' : CapGap (sumCS J₀) (sumSmLoop S'.neg) d') (bn' : CapGap (sumCS J₀) (sumSmLoop S').neg d') (hS : S = S') (hd : d = d') (o : Or (capF a k)) :
    loopOr bn'' bn' rfl (sumSmLoop_neg S') (sumOr hk bn bn'' (negOr hk b bn z' h' (endCast a b rfl hS hd o))) = endCast an' bn' rfl (congrArg (fun T => (sumSmLoop T).neg) hS) hd (loopOr an'' an' rfl (sumSmLoop_neg S) (sumOr hk an an'' (negOr hk a an z h o))) := by
  subst hS hd; rfl

/-- The map of the fibre may be replaced by an equal one. -/
theorem glue_near_refl {J₁ : ComplexStr V} (hk : 2 ≤ k) (a : CapGap J₀ S d) (b : CapGap J₁ S' d') (hJ : J₀ = J₁) (hS : S = S') (hd : d = d') {γ : V ≃L[ℝ] V} (hγ : γ = .refl ℝ V)
    (h : Orientation.Near (Orientation.mapE (show 2 ≤ k + 1 by omega) γ hd a.pos.le b.pos.le) (Orientation.mapE hk γ hd a.pos.le b.pos.le) (capF a k) (capF b k)) (r : Or (capF a k)) : Orientation.glue h r = endCast a b hJ hS hd r := by
  subst hγ; exact glue_mapE_refl hk a b hJ hS hd h r

/-- The kernel of the asymptotic operator is finite-dimensional. -/
instance finiteDimensional_kerS : FiniteDimensional ℝ (kerLoops (sumCS J₀) (sumSmLoop S).1) := SFT.Fredholm.finiteDimensional_kerLoops (sumSmLoop S).2.1
instance completeSpace_kerS : CompleteSpace (kerLoops (sumCS J₀) (sumSmLoop S).1) := FiniteDimensional.complete ℝ _

end Ends

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} (𝒜 : Ambient J Φ) (h : W.IsSmoothCylMap J.Jtilde a u)

namespace OrbitData

namespace IsCylinder

variable {𝒪 : OrbitData W J a u} {p n' : W.Γ} (hC : 𝒪.IsCylinder p n')
include hC

/-- **The frames at the two punctures of a trivial cylinder are one frame**, without a change of the fibre. -/
theorem exists_cylFrames_refl : ∃ (L : LimFrames 𝒜 h 𝒪) (c : CylFrames L.pf p n' (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p))), c.γp = ContinuousLinearEquiv.refl ℝ (SumV (GWMemoir.StdE (n - 1))) ∧ c.γn = ContinuousLinearEquiv.refl ℝ (SumV (GWMemoir.StdE (n - 1))) ∧
    ∀ q, (L.Θ p).Λ (X.polar (𝒪.φ p) q) = oG 𝒜 (𝒪.P p) (𝒪.ψ p) ((𝒪.P p).k * q.2) := by
  obtain ⟨L, hL⟩ := exists_limFrames 𝒜 h fun x => (hC.all x).elim (fun e => e ▸ hC.exact_p) fun e => e ▸ hC.exact_n
  have ex : ∀ y ∉ W.pts, ∃ q, X.polar (𝒪.φ p) q = y := fun y hy => exists_polar_eq (𝒪.end_ p).end_ (by rw [hC.source]; exact fun e => hy (e ▸ Or.inl n'.2)) fun e => hy (e ▸ Or.inl p.2)
  have ekp : 𝒪.sk p = (𝒪.P p).k := by rw [sk, hC.pos, one_mul]
  have ekn : 𝒪.sk n' = -(𝒪.P p).k := by rw [sk, hC.neg, hC.P_eq]; ring
  have lp : (L.Θ p).S = (sumSmLoop (𝒪.orb p)).1 := congrArg Subtype.val ((L.loop p).trans hC.loop_p)
  have ln : (L.Θ n').S = (sumSmLoop (𝒪.orb p)).neg.1 := congrArg Subtype.val ((L.loop n').trans hC.loop_n)
  refine ⟨L, {
    γp := .refl ℝ _
    γn := .refl ℝ _
    ne := hC.ne
    pts := hC.pts
    Up := fun y hy => ?_
    Un := fun y hy => ?_
    tgt_p := fun q => ?_
    tgt_n := fun q => ?_
    polar := fun q => ?_
    ds := fun y hy => ?_
    frame := fun y hy v => ?_
    Jp := fun v => ?_
    Jn := fun v => ?_
    Sp := fun t v => ?_
    Sn := fun t v => ?_
    zo := fun q v => ?_
    w := fun m => ?_ }, rfl, rfl, fun q => by rw [(hL p).2.2.1, ekp]⟩
  · change y ∈ (L.Θ p).U; rw [(hL p).1, hC.source]; exact hy
  · change y ∈ (L.Θ n').U; rw [(hL n').1, hC.source']; exact hy
  · change _ ∈ (L.Θ p).φ.target; rw [L.chart, hC.coord.target]; exact mem_univ _
  · change _ ∈ (L.Θ n').φ.target; rw [L.chart, hC.coord.target']; exact mem_univ _
  · change X.polar (L.Θ n').φ q = X.polar (L.Θ p).φ (-q); rw [L.chart, L.chart]; exact hC.coord.polar_neg q
  · change X.ds (L.Θ n').φ y = -X.ds (L.Θ p).φ y
    obtain ⟨q, rfl⟩ := ex y hy
    rw [L.chart, L.chart]; exact hC.coord.ds_neg q
  · change (L.Θ n').Λ y v = (L.Θ p).Λ y v
    obtain ⟨q, rfl⟩ := ex y hy
    have e : X.polar (𝒪.φ p) q = X.polar (𝒪.φ n') (-q) := by rw [hC.coord.polar_neg, neg_neg]
    rw [(hL p).2.2.1, e, (hL n').2.2.1, ekp, ekn, hC.P_eq, hC.ψ_eq, Prod.snd_neg, neg_mul_neg]
  · change _ = (L.Θ p).J₀.J v; rw [L.cx]; rfl
  · change _ = (L.Θ n').J₀.J v; rw [L.cx]; rfl
  · change _ = (L.Θ p).S t v; rw [lp]; rfl
  · change _ = (L.Θ n').S t v; rw [ln]; rfl
  · change (L.Θ p).zo (X.polar (L.Θ p).φ q) v = _
    rw [L.chart, (hL p).2.2.2, hC.loop_p]; rfl
  · change W.w m (L.Θ p).x = W.w m (L.Θ n').x
    rw [L.at_x, L.at_x]; exact hC.w_eq m

variable {ℓ m : ℕ} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} (hU : 𝒪.Uses 𝔉 m)
include hU

theorem loop_at_p : 𝔉.loop (𝒪.at_ p) = 𝒪.orb p := by
  have key : ∀ (ψ ψ' : SpecialCoord J (stdCS (n - 1))) (_ : ψ = ψ') (h1 : ψ.IsFor (𝒪.P p)) (h2 : ψ'.IsFor (𝒪.P p)), orbS (𝒪.end_ p).reeb h1 = orbS (𝒪.end_ p).reeb h2 := by rintro ψ _ rfl _ _; rfl
  exact key _ _ (hU.ψ_eq p).symm _ _

theorem at_eq : 𝒪.at_ n' = 𝒪.at_ p := Subtype.ext hC.P_eq

variable {𝒜 h}

omit hU in
/-- The gaps for `S₀ = S_P` and the weight of the frame. -/
theorem weight_eq (hU : 𝒪.Uses 𝔉 m) (L : LimFrames 𝒜 h 𝒪) : d.δ (some (𝒪.at_ p)) = W.w m (L.pf.Φ p).x := (hU.w_eq p).trans (by rw [L.pf.at_x])

variable (hk : 2 ≤ ℓ + m) [Fintype W.Γ] [DecidableEq W.Γ]

/-- The orientation of the end at the positive puncture. -/
theorem ends_p (L : LimFrames 𝒜 h 𝒪) (c : CylFrames L.pf p n' (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p))) (hγ : c.γp = ContinuousLinearEquiv.refl ℝ (SumV (GWMemoir.StdE (n - 1)))) (a₀ : CapGap (stdCS (n - 1)) (𝒪.orb p) (W.w m (L.pf.Φ p).x)) (a' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)) (W.w m (L.pf.Φ p).x)) :
    L.ends hU hk p = Orientation.glue (c.nearU_p hk a') (sumOr hk a₀ a' (endCast (𝔉.gap (𝒪.at_ p)) a₀ rfl (hC.loop_at_p hU) (weight_eq hC hU L) (𝔉.o (𝒪.at_ p)))) := by
  classical
  have hl : sumSmLoop (𝒪.orb p) = (L.pf.Φ p).loop := hC.loop_p.symm.trans (L.loop p).symm
  have h1 := glue_near_refl hk a' (capGap_frame (S := (L.pf.Φ p).loop) m (L.pf.Φ p).gap) (L.cx p).symm hl rfl hγ (c.nearU_p hk a') (sumOr hk a₀ a' (endCast (𝔉.gap (𝒪.at_ p)) a₀ rfl (hC.loop_at_p hU) (weight_eq hC hU L) (𝔉.o (𝒪.at_ p))))
  have h2 := sumOr_endCast hk (𝔉.gap (𝒪.at_ p)) a₀ (𝔉.gapS (𝒪.at_ p)) a' (hC.loop_at_p hU) (weight_eq hC hU L) (𝔉.o (𝒪.at_ p))
  have h3 : 𝔉.endO (𝒪.ε p = 1) (𝒪.at_ p) hk = endCast (𝔉.gapS (𝒪.at_ p)) (𝔉.gapE (𝒪.ε p = 1) (𝒪.at_ p)) rfl (if_pos hC.pos).symm rfl (𝔉.pos hk (𝒪.at_ p)) := dif_pos hC.pos
  refine Eq.trans ?_ h1.symm
  rw [h2]
  refine Eq.trans ?_ (endCast_endCast _ _ _ _ _ _ _ _ _ _).symm
  refine (congrArg (endCast _ _ _ _ _) h3).trans ?_
  exact endCast_endCast _ _ _ _ _ _ _ _ _ _

/-- The orientation of the end at the negative puncture. -/
theorem ends_n (L : LimFrames 𝒜 h 𝒪) (c : CylFrames L.pf p n' (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p))) (hγ : c.γn = ContinuousLinearEquiv.refl ℝ (SumV (GWMemoir.StdE (n - 1)))) (a₀ : CapGap (stdCS (n - 1)) (𝒪.orb p) (W.w m (L.pf.Φ p).x)) (a' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)) (W.w m (L.pf.Φ p).x))
    (b : CapGap (stdCS (n - 1)) (𝒪.orb p).neg (W.w m (L.pf.Φ p).x)) (z : CapGap (stdCS (n - 1)) (Mdl.zeroLoop (GWMemoir.StdE (n - 1))) (W.w m (L.pf.Φ p).x)) (hg : ∀ μ ∈ specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (𝒪.orb p).1), W.w m (L.pf.Φ p).x < |μ|)
    (b'' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p).neg) (W.w m (L.pf.Φ p).x)) (b' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).neg (W.w m (L.pf.Φ p).x)) :
    L.ends hU hk n' = Orientation.glue (c.nearU_n hk a' b') (loopOr b'' b' rfl (sumSmLoop_neg (𝒪.orb p)) (sumOr hk b b'' (negOr hk a₀ b z hg (endCast (𝔉.gap (𝒪.at_ p)) a₀ rfl (hC.loop_at_p hU) (weight_eq hC hU L) (𝔉.o (𝒪.at_ p)))))) := by
  classical
  have hl : (sumSmLoop (𝒪.orb p)).neg = (L.pf.Φ n').loop := hC.loop_n.symm.trans (L.loop n').symm
  have hne : ¬ 𝒪.ε n' = 1 := by rw [hC.neg]; norm_num
  have h1 := glue_near_refl hk b' (capGap_frame (S := (L.pf.Φ n').loop) m (L.pf.Φ n').gap) (L.cx n').symm hl (c.w m) hγ (c.nearU_n hk a' b') (loopOr b'' b' rfl (sumSmLoop_neg (𝒪.orb p)) (sumOr hk b b'' (negOr hk a₀ b z hg (endCast (𝔉.gap (𝒪.at_ p)) a₀ rfl (hC.loop_at_p hU) (weight_eq hC hU L) (𝔉.o (𝒪.at_ p))))))
  have h2 := negEnd_endCast hk (𝔉.gap (𝒪.at_ p)) (𝔉.gap_neg (𝒪.at_ p)) (capGap_zero (d.pos _) (d.lt _)) (𝔉.spec (𝒪.at_ p)) (CapGap.sum (d.pos _) (d.lt _) (𝔉.spec_neg (𝒪.at_ p))) (𝔉.gapS_neg (𝒪.at_ p)) a₀ b z hg b'' b' (hC.loop_at_p hU) (weight_eq hC hU L) (𝔉.o (𝒪.at_ p))
  have h3 : 𝔉.endO (𝒪.ε n' = 1) (𝒪.at_ n') hk = endCast (𝔉.gapS_neg (𝒪.at_ n')) (𝔉.gapE (𝒪.ε n' = 1) (𝒪.at_ n')) rfl (if_neg hne).symm rfl (𝔉.neg hk (𝒪.at_ n')) := dif_neg hne
  have h4 : ∀ (P P' : orbits H) (e : P = P'), 𝔉.neg hk P = endCast (𝔉.gapS_neg P') (𝔉.gapS_neg P) rfl (by rw [e]) (by rw [e]) (𝔉.neg hk P') := by rintro P _ rfl; rfl
  refine Eq.trans ?_ h1.symm
  rw [h2]
  refine Eq.trans ?_ (endCast_endCast _ _ _ _ _ _ _ _ _ _).symm
  refine (congrArg (endCast _ _ _ _ _) (h3.trans (congrArg (endCast _ _ _ _ _) (h4 _ _ (hC.at_eq hU))))).trans ?_
  refine (congrArg (endCast _ _ _ _ _) (endCast_endCast _ _ _ _ _ _ _ _ _ _)).trans ?_
  exact endCast_endCast _ _ _ _ _ _ _ _ _ _

omit hU hC in
theorem nodup_pair (hC : 𝒪.IsCylinder p n') : [p, n'].Nodup := by simpa using hC.ne
omit hU hC in
theorem mem_pair (hC : 𝒪.IsCylinder p n') (x : W.Γ) : x ∈ [p, n'] := by rcases hC.all x with rfl | rfl <;> simp

set_option maxHeartbeats 1000000 in
/-- **The orientation `mapOr` of a trivial cylinder** for the order (positive puncture, negative puncture). `E`, `E'` are the coordinates on the cylinder with the trivialization along the orbit, `D` is the operator `∂_s + J∂_t + S(t)` there, and `n0` puts the constants which are opposite at the two ends beside it; the operator which one obtains is an isomorphism. With the complex orientation of these constants the orientation is `1 ⊗ 1*`, for even and for odd orbits. -/
theorem exists_mapOr {hℓ : 2 ≤ ℓ} : ∃ (δ₀ : ℝ) (a' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)) δ₀) (hS : ∀ ν ∈ specSet (SFT.Fredholm.asymOp (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).1), |ν| ≤ δ₀ → ν = 0) (h0 : (0 : ℝ) ∉ specSet (SFT.Fredholm.asymOp (stdCS (n - 1)) (𝒪.orb p).1))
    (E₁ : Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) a'.pos.le ≃L[ℝ] (sec (isMatched_mapBundle 𝒜 h) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) (E₂ : Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m) a'.pos.le ≃L[ℝ] ((mapBundle 𝒜 h).sp ℓ hℓ) m)
    (D : FredholmOp (Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) a'.pos.le) (Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m) a'.pos.le)) (N : Orientation.Near E₁ E₂ D (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m))
    (n0 : Orientation.Near (ContinuousLinearEquiv.prodComm ℝ (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).1) (Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m + 1) a'.pos.le)) (punitE (Mdl.Sp (SumV (GWMemoir.StdE (n - 1))) (ℓ + m) a'.pos.le)).symm
      (Orientation.prodOp (Orientation.zK (kerLoops (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).1)) D) (antiOp (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m) a'.pos.le (sumSmLoop (𝒪.orb p)).2.2 a'.pos hS (sumSmLoop (𝒪.orb p)).2.1)) (r : Or D),
    (∀ v q, sev (isMatched_mapBundle 𝒜 h) (hℓ.trans (Nat.le_succ ℓ)) m (X.polar (𝒪.φ p) q) (E₁ v) = oG 𝒜 (𝒪.P p) (𝒪.ψ p) ((𝒪.P p).k * q.2) (Mdl.val (show 2 ≤ ℓ + m + 1 by omega) v q)) ∧
      (∀ v q, (mapBundle 𝒜 h).ev hℓ m (X.polar (𝒪.φ p) q) (E₂ v) (X.ds (𝒪.φ p) (X.polar (𝒪.φ p) q)) = (1 / 2 : ℝ) • oG 𝒜 (𝒪.P p) (𝒪.ψ p) ((𝒪.P p).k * q.2) (Mdl.val hk v q)) ∧
      (∀ v, (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m).1 (E₁ v) = E₂ (D.1 v)) ∧
      (∀ q, (antiOp (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m) a'.pos.le (sumSmLoop (𝒪.orb p)).2.2 a'.pos hS (sumSmLoop (𝒪.orb p)).2.1).1 q = D.1 q.1 + (antiOp (Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (ℓ + m) a'.pos.le (sumSmLoop (𝒪.orb p)).2.2 a'.pos hS (sumSmLoop (𝒪.orb p)).2.1).1 (0, q.2)) ∧ mapOr 𝒜 h hℓ hU hC.nodup_pair hC.mem_pair = Orientation.glue N r ∧
      Orientation.glue n0 (sumRay (cstOr h0) r) = unitOr (isIso_antiOp (b := Mdl.bas (SumV (GWMemoir.StdE (n - 1)))) (k := ℓ + m) (hδ := a'.pos.le) (sumSmLoop (𝒪.orb p)).2.2 a'.pos hS (sumSmLoop (𝒪.orb p)).2.1) := by
  obtain ⟨L, c, h1, h2, h3⟩ := hC.exists_cylFrames_refl 𝒜 h
  obtain ⟨𝒞, -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L.pf) (N := fun _ => univ) fun _ => univ_mem
  have ew := weight_eq hC hU L
  have el := hC.loop_at_p hU
  have k1 := 𝔉.gap (𝒪.at_ p); have k2 := 𝔉.gap_neg (𝒪.at_ p); have k3 := 𝔉.spec (𝒪.at_ p); have k4 := 𝔉.spec_neg (𝒪.at_ p)
  rw [el, ew] at k1 k2 k3 k4
  have hlt := k1.lt
  have a' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)) (W.w m (L.pf.Φ p).x) := CapGap.sum k1.pos hlt k3
  have b'' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p).neg) (W.w m (L.pf.Φ p).x) := CapGap.sum k1.pos hlt k4
  have b' : CapGap (sumCS (stdCS (n - 1))) (sumSmLoop (𝒪.orb p)).neg (W.w m (L.pf.Φ p).x) := sumSmLoop_neg (𝒪.orb p) ▸ b''
  have z : CapGap (stdCS (n - 1)) (Mdl.zeroLoop (GWMemoir.StdE (n - 1))) (W.w m (L.pf.Φ p).x) := capGap_zero k1.pos hlt
  have hS := SFT.Fredholm.spec_sum hlt k3
  have h0 := zero_notMem_spec k1 k3
  obtain ⟨E₁, E₂, D, N, n0, r, r1, r2, r3, r4, r5⟩ := c.glue_unit 𝒞 hk k1 k2 z k3 a' b'' b' hS h0 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) _ (hC.ends_p hU hk L c h1 k1 a') (hC.ends_n hU hk L c h2 k1 a' k2 z k3 b'' b')
    (mapOr_spec 𝒜 h hℓ hU hC.nodup_pair hC.mem_pair L 𝒞)
  have eφ : (L.pf.Φ p).φ = 𝒪.φ p := L.chart p
  have hD : IsLnOp hk (sumCS (stdCS (n - 1))) D.1 fun q => (sumSmLoop (𝒪.orb p)).1 (q.2 : S¹) := by
    have g1 := c.isLnOp r1 r2 𝒞 (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) Finset.univ
    have e1 : crF m (isMatched_mapBundle 𝒜 h) hℓ (𝒞.isZeroOrder (isZeroOrder_mapTerm 𝒜 h) Finset.univ) (𝒞.hasFrame (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) Finset.univ) = floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m := surfEx_univ 𝒞 (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds)
    have e2 : (fun q : ℝ × ℝ => CylFrames.fac 𝒞 p n' Finset.univ q • (sumSmLoop (𝒪.orb p)).1 (q.2 : S¹)) = fun q => (sumSmLoop (𝒪.orb p)).1 (q.2 : S¹) := funext fun q => by
      rw [CylFrames.fac, if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), sub_zero, sub_zero, one_smul]
    have e3 : E₂.symm.toContinuousLinearMap ∘L (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m).1 ∘L E₁.toContinuousLinearMap = D.1 := ContinuousLinearMap.ext fun v => (congrArg E₂.symm (r3 v)).trans (E₂.symm_apply_apply _)
    rw [e1, e2, e3] at g1
    exact g1
  obtain ⟨La, hLa⟩ := anti_eq (J₀ := stdCS (n - 1)) (S := 𝒪.orb p) hk k1 hS hD
  refine ⟨_, a', hS, h0, E₁, E₂, D, N, n0, r, fun v q => ?_, fun v q => ?_, r3, fun q => ?_, r4, r5⟩
  · have := r1 v q
    rw [eφ, h1] at this
    exact this.trans (congrArg (fun T : _ →L[ℝ] _ => T _) (h3 q))
  · have := r2 v q
    rw [eφ, h1] at this
    exact this.trans (congrArg (fun T : _ →L[ℝ] _ => (1 / 2 : ℝ) • T _) (h3 q))
  · rw [hLa, hLa, map_zero, zero_add]

end IsCylinder

end OrbitData

/-! ## 4. Other coordinates at the punctures -/

section Coord

variable {𝒜 h} {ℓ m : ℕ} {hℓ : 2 ≤ ℓ} {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)} [Fintype W.Γ] [DecidableEq W.Γ] {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **If no orbit is bad, `mapOr` is the same for all coordinates at the punctures**, whatever their markers are. -/
theorem mapOr_eq_of_good {𝒪 𝒪' : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) (hU' : 𝒪'.Uses 𝔉 m) (hg : ∀ x, ¬ IsBad H (𝒪.P x)) : mapOr 𝒜 h hℓ hU' hl hl' = mapOr 𝒜 h hℓ hU hl hl' := by
  classical
  obtain ⟨j, -, e⟩ := exists_mapOr_eq (𝒜 := 𝒜) (h := h) (hℓ := hℓ) hl hl' hU hU'
  rw [e, Finset.sum_eq_zero fun x _ => by rw [if_neg (hg x), mul_zero]]
  exact (sgZ_cast 0 _).trans (sgn_of_even (by simp) _)

/-- **The coordinates of the cylinder.** Let the map be a trivial cylinder over a good orbit, `(T s + c, γ(k t))` in coordinates `φ`, `1/φ`. For all data `𝒪` at the two punctures which use `𝔉` there are data `𝒪'` with `𝒪'.IsCylinder` for which `mapOr` is the same. -/
theorem exists_mapOr_eq_isCylinder {𝒪 : OrbitData W J a u} (hU : 𝒪.Uses 𝔉 m) {p n' : W.Γ} {φ φ' : OpenPartialHomeomorph X.S ℂ} (hconn : connectedComponent p.1 = univ) (hc : X.IsCylCoord p.1 n'.1 φ φ') (hpts : ∀ y ∈ W.pts, y = p.1 ∨ y = n'.1) (hne : p ≠ n')
    {γ : EmbeddedLoop E Q} (hγ : γ ∈ (𝒪.P p).reps) {c : ℝ} (h1 : ∀ q, a (X.polar φ q) = (𝒪.P p).T * q.1 + c) (h2 : ∀ q : ℝ × ℝ, u (X.polar φ q) = γ.1 (((𝒪.P p).k * q.2 : ℝ) : S¹)) (hw : ∀ m, W.w m p.1 = W.w m n'.1) (hg : ¬ IsBad H (𝒪.P p)) :
    ∃ (𝒪' : OrbitData W J a u) (_ : 𝒪'.IsCylinder p n') (hU' : 𝒪'.Uses 𝔉 m), 𝒪'.P = 𝒪.P ∧ mapOr 𝒜 h hℓ hU' hl hl' = mapOr 𝒜 h hℓ hU hl hl' := by
  obtain ⟨𝒪', hC, hU', hP⟩ := OrbitData.exists_isCylinder hU hconn hc hpts hne hγ h1 h2 hw
  refine ⟨𝒪', hC, hU', hP, mapOr_eq_of_good hl hl' hU hU' fun x => ?_⟩
  rcases hC.all x with rfl | rfl
  · exact hg
  · rw [← congrFun hP, hC.P_eq, congrFun hP]; exact hg

end Coord

end SFT
