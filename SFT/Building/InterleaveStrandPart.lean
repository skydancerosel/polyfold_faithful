import SFT.Building.InterleaveStrandIface
import SFT.Building.ConvergesNeckPoints

/-!
# Interleaving: the interface pairs on the chains of a part

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lectures 3.1 to 3.4 and 12.3; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in Symplectic Field Theory* (arXiv math/0308183), Chapter 9.

Let the buildings `C'` lie in the glued surfaces of `C` by embeddings `Φ_i`, and let the maps `(a_i, u_i)` on the surfaces of `C` be those of `C'` on the image of `Φ_i`, up to a constant (`FamConv.PartOn`).  An interface pair of the limit
of `C'` is a chain of interface pairs and trivial cylinders of the limit of `C`.

* `FamConv.hasIface_of_strand`: the coordinates at an interface pair of a chain, if the map is a trivial cylinder up to a glued remainder along the chain;
* **`FamConv.hasIface_chain`**: all interface pairs on the chain of an interface pair of `C'`;
* **`FamConv.hasIface_end`**, **`FamConv.hasFree_end`**: the interface pairs on the chain which begins at a free puncture of `C'`, and the free puncture at its end;
* `FamConv.hasFree_direct`: a free puncture of `C'` which is a free puncture of `C`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Polyfold _root_.Polyfold.CylinderSobolev
open GWMemoir GWMemoir.General GWMemoir.Neck SFT.Orbit SFT.Filler

noncomputable section

namespace SFT

open SmallDiskStructure BuildingDisks NodedSurface EndSystem

section Half

variable {N : ℕ} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- **The change of the direction**: a convergent family at a negative end as a family at a positive end. -/
theorem exists_tendsto_pos {h : ι → (negSc N δ h0 hmono) 0} {h₀ : (negSc N δ h0 hmono) 0} (hh : Tendsto h l (𝓝 h₀)) :
    ∃ (g : ι → (posSc N δ h0 hmono) 0) (g₀ : (posSc N δ h0 hmono) 0), Tendsto g l (𝓝 g₀) ∧ (∀ i, ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP (g i) (upP p) = halfN (h i) (dnP p)) ∧
      ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP g₀ (upP p) = halfN h₀ (dnP p) := by
  choose u u₀ h1 h2 h3 using fun c => exists_tendsto_lift (qNo 3 δ h0 hmono 0) (Submodule.mkQ_surjective _) (tendsto_pi_nhds.1 hh c)
  have key : ∀ (u : Option (Fin N) → H (3 + 0) (δ_nonneg δ h0 hmono 0)) (p : ℝ × ℝ), 0 ≤ p.1 → halfP (h0 := h0) (hmono := hmono) (fun c => qPo 3 δ h0 hmono 0 (Neck.reflH 0 0 (u c))) (upP p) =
      halfN (h0 := h0) (hmono := hmono) (fun c => qNo 3 δ h0 hmono 0 (u c)) (dnP p) := fun u p hp => crd_ext fun c => by
    rw [crd_halfN_dnP _ hp, crd_halfP_upP _ hp, repC_reflH]
  refine ⟨fun i c => qPo 3 δ h0 hmono 0 (Neck.reflH 0 0 (u c i)), fun c => qPo 3 δ h0 hmono 0 (Neck.reflH 0 0 (u₀ c)), ?_, fun i p hp => ?_, fun p hp => ?_⟩
  · exact tendsto_pi_nhds.2 fun c => ((qPo 3 δ h0 hmono 0).continuous.tendsto _).comp (((Neck.reflH 0 0).continuous.tendsto _).comp (h1 c))
  · rw [show h i = fun c => qNo 3 δ h0 hmono 0 (u c i) from funext fun c => (h2 c i).symm]; exact key _ p hp
  · rw [show h₀ = fun c => qNo 3 δ h0 hmono 0 (u₀ c) from funext fun c => (h3 c).symm]; exact key _ p hp

/-- **The element on a neck** is a trivial cylinder up to the glued remainder. -/
theorem ifNeck_eq_glRem (hβ : IsCutoff β) {o : WOrbitRN N} {γ₀ : S1 → RN N} {r : ℝ} {P : W4} {h : (WeightedOrbit.sc o) 0} {ax ay : (posSc N δ h0 hmono) 0} (hr : 0 < r) (hd : (r, P.2.1 - P.1) ∈ rhoDomain o.T)
    (hx : ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP ax (upP p) = valP h (upP p)) (hy : ∀ p : ℝ × ℝ, 0 ≤ p.1 → halfP ay (upP p) = valN h (dnP p)) {p : ℝ × ℝ} (hp : 0 ≤ p.1) (hp' : p.1 ≤ glLength (parGl o.T (r, P))) :
    ifNeck β o γ₀ r P h p = stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p + glRem β (glLength (parGl o.T (r, P))) (glTwist (parGl o.T (r, P))) ax ay p := by
  have h1 : tShift (expProfile r) (ifY o γ₀ P h (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2)) = stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p + valN h (dnP (glLength (parGl o.T (r, P)) - p.1, glTwist (parGl o.T (r, P)) - p.2)) :=
    low_of_up hr hd rfl rfl
  rw [ifNeck, h1, ifX, glRem, hx p hp, hy _ (by change 0 ≤ glLength (parGl o.T (r, P)) - p.1; linarith)]
  have s1 := hβ.symm (p.1 - glLength (parGl o.T (r, P)) / 2)
  rw [show glLength (parGl o.T (r, P)) / 2 - p.1 = -(p.1 - glLength (parGl o.T (r, P)) / 2) by ring]
  generalize stdEnd (loopR γ₀) o.T o.k P.1 P.2.2.1 p = Z
  generalize valN h _ = V
  generalize valP h _ = U
  generalize β (-(p.1 - glLength (parGl o.T (r, P)) / 2)) = b₁ at s1 ⊢
  generalize β (p.1 - glLength (parGl o.T (r, P)) / 2) = b₂ at s1 ⊢
  calc _ = (b₁ + b₂) • Z + (b₂ • U + b₁ • V) := by module
    _ = _ := by rw [s1, one_smul]

/-- A remainder at one end is a glued remainder of a long neck. -/
lemma glRem_zero (hβ : IsCutoff β) {R : ℝ} (ϑ : ℝ) (h : (posSc N δ h0 hmono) 0) {p : ℝ × ℝ} (hp : p.1 ≤ R / 2 - 1) : glRem β R ϑ h 0 p = halfP h (upP p) := by
  rw [glRem, hβ.one_of_le _ (by linarith), one_smul, halfP_zero_val, smul_zero, add_zero]

end Half

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {n : ℕ}
  {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {δ : WeightSequence J}
  {I : Type} [Fintype I] {Y : I → NodalSurface 0} {B : BuildingData H (NodedSurface.sigma Y)} {hB : B.IsBuilding 3 (δ.δ 0).δ} {P₀ F₀ : Set (NodedSurface.sigma Y).S} {N : ℕ}
  {L : BaseLoops B N} {v₀ : (ZSp δ hB N) 0}

/-- The interface pair is given by one of its points. -/
lemma src_inj (d : Bool) {z z' : IfacePair B} (h : src d z = src d z') : z = z' := by
  cases d
  · exact Subtype.ext (Prod.ext (Sym2.congr_left.1 ((NodedSurface.sigma Y).disjoint _ z.2.1 _ ((show z.1.2 = z'.1.2 from h) ▸ z'.2.1) z.1.2 (Sym2.mem_mk_right _ _) (Sym2.mem_mk_right _ _))) h)
  · exact Subtype.ext (Prod.ext h (Sym2.congr_right.1 ((NodedSurface.sigma Y).disjoint _ z.2.1 _ ((show z.1.1 = z'.1.1 from h) ▸ z'.2.1) z.1.1 (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))))

namespace FamConv

variable {𝓕 : BuildingFamily B P₀ F₀} {β : ℝ → ℝ} {ι : Type*} {l : Filter ι} {αs : ι → Building H 3 (δ.δ 0).δ} {d : Bool} {P : orbits H} {γ : EmbeddedLoop E Q}

/-! ## 1. One interface pair on a chain -/

/-- A chain with at least one step is long. -/
lemma tot_atTop (C : FamConv 𝓕 L β v₀ l αs) (hpos : ∀ᶠ i in l, ∀ z, 0 < C.rr z i) {w : List (Step B)} {x y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x w y) (hne : w ≠ []) : Tendsto (fun i => (C.tot i w).1) l atTop := by
  cases w with
  | nil => exact absurd rfl hne
  | cons σ w =>
    refine tendsto_atTop.2 fun b => ?_
    have hl : ∀ᶠ i in l, ∀ z, 0 < C.rr z i → 0 ≤ C.len z i := by
      have := Fintype.ofFinite (IfacePair B)
      exact eventually_all.2 fun z => (C.eventually_len z 0).mono fun i h h' => (h h').le
    filter_upwards [C.eventually_len σ.z b, hpos, hl] with i h1 h2 h3
    have h4 := (C.walkPt_add [] w hw.2.2 (fun τ _ => h2 _) h3).1
    have h5 := h1 (h2 _)
    have h6 := hw.2.1.discs.nonneg
    change b ≤ C.len σ.z i + σ.e.1 + (C.tot i w).1
    linarith

/-- At an interface pair behind a cylinder the remainder of the limit vanishes. -/
lemma rem_of_walk {w : List (Step B)} {x : (NodedSurface.sigma Y).S} {z : IfacePair B} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x w (src d z)) (hne : w ≠ []) {p : ℝ × ℝ} (hp : 0 ≤ p.1) : rem 𝓕.𝔅 L v₀ d z p = 0 := by
  cases w with
  | nil => exact absurd rfl hne
  | cons σ w =>
    obtain ⟨τ, hτ, e⟩ := hw.exists_last
    exact hτ.rem_src e hp

/-- **The coordinates of a map at the interface pair of a step of a chain**, if along the chain the map is a trivial cylinder up to the remainder of a neck of length `R_i`, whose end is far from the step. -/
theorem hasIface_of_strand (C : FamConv 𝓕 L β v₀ l αs) (hβ : IsCutoff β) (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) (hpos : ∀ᶠ i in l, ∀ z, 0 < C.rr z i) {a₂ : ∀ i, (C.srf i).S → ℝ} {u₂ : ∀ i, (C.srf i).S → Q}
    {w₁ : List (Step B)} {σ : Step B} {w₂ : List (Step B)} {x y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ x (w₁ ++ σ :: w₂) y) {c : ℝ × ℝ} (hc : AtEnd 𝓕.𝔅 L v₀ d P γ x c) {ci : ι → ℝ × ℝ} (hci : Tendsto ci l (𝓝 c))
    {ax ay : ι → (posSc N (δ.wt (some P)) (δ.wt_pos _).le (δ.wt_mono _)) 0} {ax₀ ay₀ : (posSc N (δ.wt (some P)) (δ.wt_pos _).le (δ.wt_mono _)) 0} (tx : Tendsto ax l (𝓝 ax₀)) (ty : Tendsto ay l (𝓝 ay₀)) {R ϑ Rb : ι → ℝ}
    (hform : ∀ᶠ i in l, C.StrandForm d P γ (w₁ ++ σ :: w₂) x i (a₂ i) (u₂ i) (Rb i) (ci i) (glRem β (R i) (ϑ i) (ax i) (ay i))) (hRb : ∀ᶠ i in l, (C.tot i w₁).1 + C.len σ.z i < Rb i)
    (hR : Tendsto (fun i => R i - (C.tot i w₁).1 - C.len σ.z i) l atTop) (hfirst : ∀ z, x = src d z → ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ d z p = halfP ax₀ (upP p)) : C.HasIface a₂ u₂ σ.z := by
  obtain ⟨m, hw₁, hw₂⟩ := hw.split
  obtain ⟨rfl, hσ, hw₂⟩ := hw₂
  obtain ⟨ci', h1, h2⟩ := C.exists_strand_step hL hw hc hci 0
  have hPz := hσ.orbit
  have hγz := hL _ hPz
  obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ hPz.symm
  have tx' := (he.tendsto _).comp tx
  have ty' := (he.tendsto _).comp ty
  have eg : ∀ i q, glRem β (R i) (ϑ i) (e (ax i)) (e (ay i)) q = glRem β (R i) (ϑ i) (ax i) (ay i) q := fun i q => by simp only [glRem, he']
  have eg' : ∀ i q, glRem β (R i) (ϑ i) (e (ay i)) (e (ax i)) q = glRem β (R i) (ϑ i) (ay i) (ax i) q := fun i q => by simp only [glRem, he']
  have ha : (Tendsto (fun i => (C.tot i w₁).1) l atTop ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ d σ.z p = 0) ∨ ((∀ᶠ i in l, (C.tot i w₁).1 = 0 ∧ (C.tot i w₁).2 = 0) ∧ ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ d σ.z p = halfP (e ax₀) (upP p)) := by
    rcases eq_or_ne w₁ [] with rfl | hne
    · exact .inr ⟨.of_forall fun i => ⟨rfl, rfl⟩, fun p hp => by rw [he']; exact hfirst _ hw₁ p hp⟩
    · exact .inl ⟨C.tot_atTop hpos hw₁ hne, fun p hp => rem_of_walk hw₁ hne hp⟩
  have hlen : ∀ᶠ i in l, 0 < C.len σ.z i := by filter_upwards [C.eventually_len σ.z 0, hpos] with i h1 h2 using h1 (h2 _)
  have hzd : ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ (!d) σ.z p = 0 := fun p hp => hσ.rem_dst hp
  cases d
  · -- downwards: our neck is read from the far end
    have hz0 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ true σ.z p = 0 := hzd
    refine C.hasIface_of_low hβ σ.z hPz (hpos.mono fun i h => h _) (ci := fun i => ((ci' i).1 + ((cstW true P.1.k ((C.P i).1 σ.z)).1 - (cstW false P.1.k ((C.P i).1 σ.z)).1), (ci' i).2 + ((cstW true P.1.k ((C.P i).1 σ.z)).2 - (cstW false P.1.k ((C.P i).1 σ.z)).2)))
      ?_ ty' tx' (R := R) (ϑ := ϑ) (A := fun i => R i - (C.tot i w₁).1 - C.len σ.z i) (a := fun i => ϑ i - (C.tot i w₁).2 - C.twi σ.z i) ?_ (.inl ⟨hR, hz0⟩) ?_
    · have t := fun d => ((continuous_cstW d P.1.k).tendsto _).comp (C.parI_lim σ.z)
      have h3 := h1.add ((t true).sub (t false))
      rw [← cst_eq v₀ _ σ.z hPz, ← cst_eq v₀ _ σ.z hPz, add_sub_cancel] at h3
      exact h3
    · filter_upwards [h2, hform, hpos, hRb, hR.eventually_ge_atTop 0, hlen] with i k1 k2 k3 k4 k5 k6
      obtain ⟨b1, b2⟩ := k1 fun τ _ => k3 _
      refine ⟨k5, by linarith, fun p hp hp' => ?_⟩
      have h3 := (b2 _ _ _ _ k2).2 (-p) (by change -C.len σ.z i < -p.1; linarith) (by change -p.1 ≤ σ.e.1 + 0; linarith [hσ.discs.nonneg]) (WithTop.coe_lt_coe.2 (by change (C.tot i w₁).1 + (C.len σ.z i + -p.1) < Rb i; linarith))
      rw [← hσ.discs.low p hp] at h3
      change C.rdB i (a₂ i) (u₂ i) σ.z.1.1 ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart σ.z.1.1) p) = _ at h3
      rw [h3, hγz]
      have e1 := stdEnd_sub (loopR (L.emb ∘ γ.1)) (sgn false * P.1.T) (sgnK false P.1.k) ((ci' i).1 + ((cstW (!false) P.1.k ((C.P i).1 σ.z)).1 - (cstW false P.1.k ((C.P i).1 σ.z)).1))
        ((ci' i).2 + ((cstW (!false) P.1.k ((C.P i).1 σ.z)).2 - (cstW false P.1.k ((C.P i).1 σ.z)).2)) p 0
      rw [zero_sub] at e1
      rw [e1, sgn_false, show sgnK false P.1.k = -(P.1.k : ℤ) from rfl, neg_neg, neg_one_mul, neg_neg]
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, add_zero]
      congr 1
      change _ = glRem β (R i) (ϑ i) (e (ay i)) (e (ax i)) _
      rw [eg', ← glRem_rev β (R i) (ϑ i) (ax i) (ay i)]
      congr 1
      exact Prod.ext (by simp only [Prod.fst_add, Prod.fst_neg]; ring) (by simp only [Prod.snd_add, Prod.snd_neg]; ring)
    · have e1 : ∀ i, R i - (R i - (C.tot i w₁).1 - C.len σ.z i) - C.len σ.z i = (C.tot i w₁).1 := fun i => by ring
      have e2 : ∀ i, ϑ i - (ϑ i - (C.tot i w₁).2 - C.twi σ.z i) - C.twi σ.z i = (C.tot i w₁).2 := fun i => by ring
      simp only [e1, e2]
      exact ha
  · have hz0 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ false σ.z p = 0 := hzd
    refine C.hasIface_of_low hβ σ.z hPz (hpos.mono fun i h => h _) h1 tx' ty' (R := R) (ϑ := ϑ) (A := fun i => (C.tot i w₁).1) (a := fun i => (C.tot i w₁).2) ?_ ha (.inl ⟨hR, hz0⟩)
    filter_upwards [h2, hform, hpos, hRb, hR.eventually_ge_atTop 0] with i k1 k2 k3 k4 k5
    obtain ⟨b1, b2⟩ := k1 fun τ _ => k3 _
    refine ⟨b1, by linarith, fun p hp hp' => ?_⟩
    have h3 := (b2 _ _ _ _ k2).1 p hp hp' (WithTop.coe_lt_coe.2 (by linarith))
    rw [sgn_true, one_mul] at h3
    rw [hγz]
    refine h3.trans (congrArg _ ?_)
    exact (eg i _).symm

/-! ## 2. The maps of a part -/

variable {I' : Type} [Fintype I'] {Y' : I' → NodalSurface 0} {B' : BuildingData H (NodedSurface.sigma Y')} {hB' : B'.IsBuilding 3 (δ.δ 0).δ} {P₀' F₀' : Set (NodedSurface.sigma Y').S}
  {𝓕' : BuildingFamily B' P₀' F₀'} {L' : BaseLoops B' N} {v₀' : (ZSp δ hB' N) 0} {ys : ι → Building H 3 (δ.δ 0).δ}

/-- **On the part of the glued surface which is a surface of `C'`, the map `(a, u)` is the map of `C'`**, up to a constant `t`, which is the difference of the heights of the floors. -/
def PartOn (C : FamConv 𝓕 L β v₀ l αs) (C' : FamConv 𝓕' L' β v₀' l ys) (ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S) (i : ι) (a : (C.srf i).S → ℝ) (u : (C.srf i).S → Q) : Prop :=
  ∃ Φ : (C'.srf i).S → (C.srf i).S, IsLink C C' ε i Φ ∧ ∃ t : ℝ, (∀ y, gluedShift (C.r i) (flo hB (ε y)) = gluedShift (C'.r i) (flo hB' y) + t) ∧
    ∀ ζ ∉ (𝓕'.gluedData (C'.pp i) (C'.a' i) (C'.u' i)).punct, a (Φ ζ) = C'.a' i ζ + t ∧ u (Φ ζ) = C'.u' i ζ

variable {C : FamConv 𝓕 L β v₀ l αs} {C' : FamConv 𝓕' L' β v₀' l ys} {ε : (NodedSurface.sigma Y').S → (NodedSurface.sigma Y).S}

lemma GoodDom.pr_notMem_punct {T : Set (NodedSurface.sigma Y).S} {i : ι} (G : C.GoodDom T i) {y : (NodedSurface.sigma Y).S} (hy : y ∈ MultiDisks.dom 𝓕.𝔅.𝒟 (gluePar (C.pp i).1)) (hy' : y ∉ B.punct) :
    𝓕.prP (C.pp i) y ∉ (𝓕.gluedData (C.pp i) (C.a' i) (C.u' i)).punct := fun h =>
  hy' (((isShape_withAngles 𝓕.𝔅 (C.pp i).1.2.2).proj_mem_glue_punct (𝓕.agrees_parO (C.pp i)) (admissible_withAngles G.dom) (𝓕.𝔅.free_subset_core _) hy).1 h)

/-- The reading of `(a, u)` at a point of the part. -/
lemma rdB_part (hLr : LoopRestr L' L ε) {i : ι} {a : (C.srf i).S → ℝ} {u : (C.srf i).S → Q} {Φ : (C'.srf i).S → (C.srf i).S} {t : ℝ} (ht : ∀ y, gluedShift (C.r i) (flo hB (ε y)) = gluedShift (C'.r i) (flo hB' y) + t)
    (ha : ∀ ζ ∉ (𝓕'.gluedData (C'.pp i) (C'.a' i) (C'.u' i)).punct, a (Φ ζ) = C'.a' i ζ + t ∧ u (Φ ζ) = C'.u' i ζ) {T : Set (NodedSurface.sigma Y').S} (G : C'.GoodDom T i) {y : (NodedSurface.sigma Y').S}
    (hy : y ∈ MultiDisks.dom 𝓕'.𝔅.𝒟 (gluePar (C'.pp i).1)) (hy' : y ∉ B'.punct) {x x₀ : (NodedSurface.sigma Y).S} (h : Φ (𝓕'.prP (C'.pp i) y) = 𝓕.prP (C.pp i) x) (hx : flo hB (ε y) = flo hB x₀) : C.rdB i a u x₀ x = C'.rd i y := by
  obtain ⟨h1, h2⟩ := ha _ (G.pr_notMem_punct hy hy')
  refine Prod.ext ?_ ?_
  · change a (𝓕.prP (C.pp i) x) - gluedShift (C.r i) (flo hB x₀) = C'.a' i (𝓕'.prP (C'.pp i) y) - gluedShift (C'.r i) (flo hB' y)
    rw [← h, h1, ← hx, ht]; ring
  · change L.emb (u (𝓕.prP (C.pp i) x)) = L'.emb (C'.u' i (𝓕'.prP (C'.pp i) y))
    rw [← h, h2, hLr.emb]

/-- The constants of the limits agree at a puncture of the part. -/
lemma atEnd_part (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hLr : LoopRestr L' L ε) (hm : ∀ y ∉ B'.punct, mapOf δ 𝓕'.𝔅 L' hB' v₀' y = mapOf δ 𝓕.𝔅 L hB v₀ (ε y)) {x' : (NodedSurface.sigma Y').S} (hx' : x' ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts)
    {R : ℝ × ℝ → Tgt N} {c : ℝ × ℝ} (h : ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕'.𝔅 L' hB' v₀' ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart x') p) = stdEnd (loopR (L'.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c.1 c.2 p + R p) :
    ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart (ε x')) p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) c.1 c.2 p + R p := fun p hp => by
  rw [← hLr.emb, ← h p hp, hm _ fun h => polar_notMem_special 𝓕'.𝔅 hx' hp (.inl h)]
  exact congrArg _ (hD x' hx' _ (expPolar_mem_ball hp)).symm

/-- **The map along the chain of an interface pair `z'` of `C'`** is a trivial cylinder up to the remainder of the long neck at `z'`. -/
theorem exists_form_neck (hβ : IsCutoff β) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hLr : LoopRestr L' L ε) (hm : ∀ y ∉ B'.punct, mapOf δ 𝓕'.𝔅 L' hB' v₀' y = mapOf δ 𝓕.𝔅 L hB v₀ (ε y)) (ho : ∀ y, B'.orbit y = B.orbit (ε y))
    (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) (hpos : ∀ᶠ i in l, ∀ z, 0 < C.rr z i) {T : Set (NodedSurface.sigma Y).S} (hs : C.StrFix T) {z' : IfacePair B'} {z₀ z : IfacePair B} (hP : B.orbit z₀.1.1 = some P) (hx : ε z'.1.1 = z₀.1.1) (hy : ε z'.1.2 = z.1.2)
    {w : List (Step B)} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1) (hT : ∀ σ ∈ w, CylOn B T σ) (hr : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (C'.rr z' i)) :
    ∃ (ci : ι → ℝ × ℝ) (c : ℝ × ℝ) (ax ay : ι → (posSc N (δ.wt (some P)) (δ.wt_pos _).le (δ.wt_mono _)) 0) (ax₀ ay₀ : (posSc N (δ.wt (some P)) (δ.wt_pos _).le (δ.wt_mono _)) 0), AtEnd 𝓕.𝔅 L v₀ true P γ z₀.1.1 c ∧ Tendsto ci l (𝓝 c) ∧
      Tendsto ax l (𝓝 ax₀) ∧ Tendsto ay l (𝓝 ay₀) ∧ (∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ true z₀ p = halfP ax₀ (upP p)) ∧ (∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ false z p = halfP ay₀ (upP p)) ∧
      ∀ᶠ i in l, ∀ a u, C.PartOn C' ε i a u → C.StrandForm true P γ w z₀.1.1 i a u (((C.tot' i z w).1 : ℝ) : WithTop ℝ) (ci i) (glRem β (C.tot' i z w).1 (C.tot' i z w).2 (ax i) (ay i)) := by
  have hPz : B.orbit z.1.1 = some P := by
    cases w with
    | nil => rw [← show z₀.1.1 = z.1.1 from hw]; exact hP
    | cons σ w =>
      obtain ⟨τ, hτ, e⟩ := hw.exists_last
      rw [← e]; exact hτ.orbit_p
  have hP' : B'.orbit z'.1.1 = some P := by rw [ho, hx, hP]
  have hγ' : L'.γ z'.1.1 = γ.1 := by rw [hLr.γ, hx]; exact hL _ hP
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have hoT : (ifaceOrb δ L' hB' z').T = P.1.T := perOf_of hP'
  have hok : (ifaceOrb δ L' hB' z').k = P.1.k := covOf_of hP'
  obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ hP'
  have t0 := fun c => tendsto_pi_nhds.1 (C'.hi_lim z') c
  have tx : Tendsto (fun i => (fun c => (C'.hi i z' c).1 : (posSc N (δ.wt (B'.orbit z'.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0)) l (𝓝 fun c => (ifaceH 𝓕'.𝔅 L' hB' z' v₀' c).1) := tendsto_pi_nhds.2 fun c => (continuous_fst.tendsto _).comp (t0 c)
  have ty : Tendsto (fun i => (fun c => (C'.hi i z' c).2 : (negSc N (δ.wt (B'.orbit z'.1.1)) (δ.wt_pos _).le (δ.wt_mono _)) 0)) l (𝓝 fun c => (ifaceH 𝓕'.𝔅 L' hB' z' v₀' c).2) := tendsto_pi_nhds.2 fun c => (continuous_snd.tendsto _).comp (t0 c)
  obtain ⟨g, g₀, g1, g2, g3⟩ := exists_tendsto_pos ty
  have m1 : z'.1.1 ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts := (mem_pts_iff hB').1 (iface_mem_pts z').1
  have m2 : z'.1.2 ∈ B'.punct ∪ (NodedSurface.sigma Y').nodalPts := (mem_pts_iff hB').1 (iface_mem_pts z').2
  have s1 := atEnd_part (𝓕 := 𝓕) (𝓕' := 𝓕') (R := rem 𝓕'.𝔅 L' v₀' true z') (c := cst v₀' true z') (γ := γ) (P := P) hD hLr hm m1 (fun p hp => by rw [← hγ']; exact mapOf_src 𝓕'.𝔅 L' v₀' true z' hP' hp)
  have s2 := atEnd_part (𝓕 := 𝓕) (𝓕' := 𝓕') (R := rem 𝓕'.𝔅 L' v₀' false z') (c := cst v₀' false z') (γ := γ) (P := P) hD hLr hm m2 (fun p hp => by rw [← hγ']; exact mapOf_src 𝓕'.𝔅 L' v₀' false z' hP' hp)
  rw [hx] at s1
  rw [hy] at s2
  refine ⟨fun i => cstW true P.1.k ((C'.P i).1 z'), cst v₀' true z', fun i => e fun c => (C'.hi i z' c).1, fun i => e (g i), e fun c => (ifaceH 𝓕'.𝔅 L' hB' z' v₀' c).1, e g₀, ⟨_, s1, fun _ h => tail_rem _ _ _ _ _ h⟩, ?_, (he.tendsto _).comp tx, (he.tendsto _).comp g1, ?_, ?_, ?_⟩
  · rw [cst_eq v₀' _ z' hP']; exact ((continuous_cstW true P.1.k).tendsto _).comp (C'.parI_lim z')
  · intro p hp
    refine Eq.trans ?_ (he' _ _).symm
    exact IsAsym.rem_eq hinj (fun p hp => by rw [← hL _ hP]; exact mapOf_src 𝓕.𝔅 L v₀ true z₀ hP hp) (fun _ h => tail_rem _ _ _ _ _ h) s1 (fun _ h => tail_rem _ _ _ _ _ h) hp
  · intro p hp
    refine Eq.trans ?_ ((he' _ _).trans (g3 p hp)).symm
    exact IsAsym.rem_eq hinj (fun p hp => by rw [← hL _ hPz]; exact mapOf_src 𝓕.𝔅 L v₀ false z hPz hp) (fun _ h => tail_rem _ _ _ _ _ h) s2 (fun _ h => tail_rem _ _ _ _ _ h) hp
  · filter_upwards [link_neck hs hD hx hy hw hT hr, C'.eventually_goodDom C'.strFix_empty, C'.iface, hr, hpos, eventually_neck (ifaceOrb δ L' hB' z') (C'.rr_lim z') (C'.parI_lim z') 0] with i k1 G k2 k3 k4 k5 a u ⟨Φ, h1, t, ht, ha⟩ p hp hp'
    obtain ⟨k6, k7, -⟩ := k1 Φ h1
    have hr0 : 0 < C'.rr z' i := (C.pos_iff (fun z => (k4 z).le) k3).2 ⟨fun _ _ => k4 _, k4 _⟩
    obtain ⟨e1, j, e2⟩ := k6 hr0
    have hp'' : p.1 < (C.tot' i z w).1 := WithTop.coe_lt_coe.1 hp'
    have h3 := k7 p hp fun _ => hp''
    rw [← e1] at hp''
    have h4 := rdB_part hLr ht ha G (G.polar_mem z' false hp fun _ => hp'') (fun h => polar_notMem_special 𝓕'.𝔅 m1 hp (.inl h)) (x₀ := z₀.1.1) h3 (by
      rw [show ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart (pairPt (.inl z', false))) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart z₀.1.1) p from (hD z'.1.1 m1 _ (expPolar_mem_ball hp)).trans (by rw [hx]; rfl)]
      exact flo_polar 𝓕.𝔅 hB (iface_mem_pts z₀).1 hp)
    refine h4.trans ?_
    have h5 := ((k2 z').neck hr0 p hp hp'').trans (ifNeck_eq_glRem hβ (ax := e fun c => (C'.hi i z' c).1) (ay := e (g i)) hr0 k5.1 (fun p hp => he' _ _) (fun p hp => (he' _ _).trans (g2 i p hp)) hp hp''.le)
    refine h5.trans ?_
    have e1' : glLength (parGl P.1.T (C'.rr z' i, (C'.P i).1 z')) = (C.tot' i z w).1 := by rw [← hoT]; exact e1
    have e2' : glTwist (parGl P.1.T (C'.rr z' i, (C'.P i).1 z')) = (C.tot' i z w).2 + j := by rw [← hoT]; exact e2
    rw [hoT, hok, hLr.emb, hγ', sgn_true, one_mul, e1', e2', glRem_int]
    rfl

lemma tot_append (C : FamConv 𝓕 L β v₀ l αs) (i : ι) (w₂ : List (Step B)) : ∀ w₁ : List (Step B), C.tot i (w₁ ++ w₂) = C.tot i w₁ + C.tot i w₂
  | [] => by rw [List.nil_append, tot, zero_add]
  | σ :: w => by rw [List.cons_append, tot, tot, tot_append C i w₂ w, add_assoc, add_assoc, add_assoc]

/-- **All interface pairs on the chain of an interface pair of `C'`.** -/
theorem hasIface_chain (hβ : IsCutoff β) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hLr : LoopRestr L' L ε) (hm : ∀ y ∉ B'.punct, mapOf δ 𝓕'.𝔅 L' hB' v₀' y = mapOf δ 𝓕.𝔅 L hB v₀ (ε y)) (ho : ∀ y, B'.orbit y = B.orbit (ε y))
    (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) (hpos : ∀ᶠ i in l, ∀ z, 0 < C.rr z i) {T : Set (NodedSurface.sigma Y).S} (hs : C.StrFix T) {z' : IfacePair B'} {z₀ z : IfacePair B} (hP : B.orbit z₀.1.1 = some P) (hx : ε z'.1.1 = z₀.1.1) (hy : ε z'.1.2 = z.1.2)
    {w : List (Step B)} (hw : IsWalk 𝓕.𝔅 L v₀ true P γ z₀.1.1 w z.1.1) (hT : ∀ σ ∈ w, CylOn B T σ) (hr : ∀ᶠ i in l, IsChainPar (C.chainPar i z w) (C'.rr z' i)) {a₂ : ∀ i, (C.srf i).S → ℝ} {u₂ : ∀ i, (C.srf i).S → Q} (h : ∀ᶠ i in l, C.PartOn C' ε i (a₂ i) (u₂ i)) :
    (∀ σ ∈ w, C.HasIface a₂ u₂ σ.z) ∧ C.HasIface a₂ u₂ z := by
  obtain ⟨ci, c, ax, ay, ax₀, ay₀, h1, h2, h3, h4, h5, h6, h7⟩ := exists_form_neck hβ hD hLr hm ho hL hpos hs hP hx hy hw hT hr
  have hform : ∀ᶠ i in l, C.StrandForm true P γ w z₀.1.1 i (a₂ i) (u₂ i) (((C.tot' i z w).1 : ℝ) : WithTop ℝ) (ci i) (glRem β (C.tot' i z w).1 (C.tot' i z w).2 (ax i) (ay i)) := by
    filter_upwards [h, h7] with i a b using b _ _ a
  have hlen : ∀ z, ∀ᶠ i in l, 0 ≤ C.len z i := fun z => by filter_upwards [C.eventually_len z 0, hpos] with i h1 h2 using (h1 (h2 _)).le
  have hlen' : ∀ z, Tendsto (fun i => C.len z i) l atTop := fun z => tendsto_atTop.2 fun b => by filter_upwards [C.eventually_len z b, hpos] with i h1 h2 using (h1 (h2 _)).le
  constructor
  · intro σ hσ
    obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hσ
    obtain ⟨m, hw₁, hw₂⟩ := hw.split
    have e : ∀ i, (C.tot' i z (w₁ ++ σ :: w₂)).1 = (C.tot i w₁).1 + C.len σ.z i + (σ.e.1 + (C.tot i w₂).1 + C.len z i) := fun i => by
      rw [tot', tot_append]
      change (C.tot i w₁).1 + (C.len σ.z i + σ.e.1 + (C.tot i w₂).1) + C.len z i = _
      ring
    have h8 : ∀ᶠ i in l, 0 ≤ σ.e.1 + (C.tot i w₂).1 := by
      have hl : ∀ᶠ i in l, ∀ z, 0 < C.rr z i → 0 ≤ C.len z i := by
        have := Fintype.ofFinite (IfacePair B)
        exact eventually_all.2 fun z => (hlen z).mono fun i h _ => h
      filter_upwards [hpos, hl] with i a b using add_nonneg hw₂.2.1.discs.nonneg (C.walkPt_add [] w₂ hw₂.2.2 (fun _ _ => a _) b).1
    refine C.hasIface_of_strand hβ hL hpos (x := z₀.1.1) hw h1 h2 h3 h4 hform ?_ ?_ fun z hz p hp => ?_
    · filter_upwards [h8, (hlen' z).eventually_gt_atTop 0] with i a b
      rw [e]; linarith
    · refine tendsto_atTop_mono' l ?_ (hlen' z)
      filter_upwards [h8] with i a
      rw [e]; linarith
    · rw [← src_inj true (z := z₀) (z' := z) hz]; exact h5 p hp
  · have hPz : B.orbit z.1.1 = some P := by
      cases w with
      | nil => rw [← show z₀.1.1 = z.1.1 from hw]; exact hP
      | cons σ w =>
        obtain ⟨τ, hτ, e⟩ := hw.exists_last
        rw [← e]; exact hτ.orbit_p
    obtain ⟨ci', k1, k2⟩ := C.exists_strand_end hL hw h1 (atEnd_src true z hPz (hL _ hPz)) h2
    obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ hPz.symm
    refine C.hasIface_of_low hβ z hPz (hpos.mono fun i h => h _) k1 ((he.tendsto _).comp h3) ((he.tendsto _).comp h4) (R := fun i => (C.tot' i z w).1) (ϑ := fun i => (C.tot' i z w).2) (A := fun i => (C.tot i w).1) (a := fun i => (C.tot i w).2) ?_ ?_
      (.inr ⟨.of_forall fun i => ⟨?_, ?_⟩, fun p hp => (h6 p hp).trans (he' _ _).symm⟩)
    · filter_upwards [k2, hform, hpos] with i a b c
      obtain ⟨a1, a2⟩ := a fun _ _ => c _
      refine ⟨a1, le_rfl, fun p hp hp' => ?_⟩
      have h8 := a2 _ _ _ _ b p hp (WithTop.coe_lt_coe.2 (by change _ < (C.tot i w).1 + C.len z i; linarith))
      rw [sgn_true, one_mul] at h8
      rw [hL _ hPz]
      refine h8.trans (congrArg _ ?_)
      simp only [glRem, comp_apply, he']; rfl
    · rcases eq_or_ne w [] with rfl | hne
      · refine .inr ⟨.of_forall fun i => ⟨rfl, rfl⟩, fun p hp => ?_⟩
        have e4 : rem 𝓕.𝔅 L v₀ true z p = rem 𝓕.𝔅 L v₀ true z₀ p := by rw [← src_inj true (z := z₀) (z' := z) hw]
        exact e4.trans ((h5 p hp).trans (he' _ _).symm)
      · exact .inl ⟨C.tot_atTop hpos hw hne, fun p hp => rem_of_walk (d := true) hw hne hp⟩
    · change (C.tot i w).1 + C.len z i - (C.tot i w).1 - C.len z i = 0; ring
    · change (C.tot i w).2 + C.twi z i - (C.tot i w).2 - C.twi z i = 0; ring

/-! ## 3. The chains at the free punctures of the part -/

/-- **The maps `(a_i, u_i)` have coordinates at the free puncture `z`**, which converge to those of `v₀`. -/
def HasFree (C : FamConv 𝓕 L β v₀ l αs) (a₂ : ∀ i, (C.srf i).S → ℝ) (u₂ : ∀ i, (C.srf i).S → Q) (z : FreePunct B) : Prop :=
  ∃ (m : ι → ℝ × ℝ) (h : ι → (frSc N δ B z.1) 0), Tendsto m l (𝓝 ((ZSp.par v₀).2 z)) ∧ Tendsto h l (𝓝 (freeH 𝓕.𝔅 L hB z v₀)) ∧ ∀ᶠ i in l, ∀ p : ℝ × ℝ, 0 ≤ p.1 →
    C.rdH i (C.r i) (a₂ i) (u₂ i) ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart z.1) p) = frStd L z.1 (m i) p + halfP (h i) (upP p)

lemma frStd_dir (L : BaseLoops B N) {x : (NodedSurface.sigma Y).S} (hP : B.orbit x = some P) (hd : x ∈ B.pos ↔ d = true) (hγ : L.γ x = γ.1) (m : ℝ × ℝ) (p : ℝ × ℝ) :
    frStd L x m p = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) m.1 m.2 p := by
  have eT : frPer B x = sgn d * P.1.T := by
    unfold frPer; rw [perOf_of hP]
    cases d
    · rw [if_neg (by simp [hd]), sgn_false, neg_one_mul]
    · rw [if_pos (hd.2 rfl), sgn_true, one_mul]
  have ek : frCov B x = sgnK d P.1.k := by
    unfold frCov; rw [covOf_of hP]
    cases d
    · rw [if_neg (by simp [hd])]; rfl
    · rw [if_pos (hd.2 rfl)]; rfl
  rw [frStd, eT, ek, hγ]

lemma free_mem {x : (NodedSurface.sigma Y).S} (h : x ∈ B.neg ∪ B.pos) : x ∈ B.punct ∪ (NodedSurface.sigma Y).nodalPts := .inl (h.elim (fun h => .inr (.inl h)) fun h => .inl (.inl h))

/-- **The map along the chain which begins at a free puncture `y'` of `C'`.** -/
theorem exists_form_end (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hLr : LoopRestr L' L ε) (hm : ∀ y ∉ B'.punct, mapOf δ 𝓕'.𝔅 L' hB' v₀' y = mapOf δ 𝓕.𝔅 L hB v₀ (ε y)) (ho : ∀ y, B'.orbit y = B.orbit (ε y))
    (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) {T : Set (NodedSurface.sigma Y).S} (hs : C.StrFix T) (y' : FreePunct B') (hd : y'.1 ∈ B'.pos ↔ d = true) {z₀ : IfacePair B} (hP : B.orbit z₀.1.1 = some P) (hx : ε y'.1 = src d z₀)
    {w : List (Step B)} {y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y) (hT : ∀ σ ∈ w, CylOn B T σ) (hst : C.IsStop d w y) :
    ∃ (ci : ι → ℝ × ℝ) (c : ℝ × ℝ) (h : ι → (posSc N (δ.wt (some P)) (δ.wt_pos _).le (δ.wt_mono _)) 0) (h₀ : (posSc N (δ.wt (some P)) (δ.wt_pos _).le (δ.wt_mono _)) 0), AtEnd 𝓕.𝔅 L v₀ d P γ (src d z₀) c ∧ Tendsto ci l (𝓝 c) ∧
      Tendsto h l (𝓝 h₀) ∧ (∀ p : ℝ × ℝ, 0 ≤ p.1 → rem 𝓕.𝔅 L v₀ d z₀ p = halfP h₀ (upP p)) ∧
      ∀ᶠ i in l, ∀ a u, C.PartOn C' ε i a u → C.StrandForm d P γ w (src d z₀) i a u ⊤ (ci i) fun p => halfP (h i) (upP p) := by
  have hP' : B'.orbit y'.1 = some P := by rw [ho, hx, orbit_src hB, hP]
  have hγ' : L'.γ y'.1 = γ.1 := by rw [hLr.γ, hx]; exact hL _ (by rw [orbit_src hB, hP])
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ hP'
  have m1 := free_mem y'.2
  have s1 := atEnd_part (𝓕 := 𝓕) (𝓕' := 𝓕') (R := fun p => halfP (freeH 𝓕'.𝔅 L' hB' y' v₀') (upP p)) (c := (ZSp.par v₀').2 y') (γ := γ) (P := P) (d := d) hD hLr hm m1 (fun p hp => by
    rw [← frStd_dir L' hP' hd hγ']; exact mapOf_free 𝓕'.𝔅 L' hB' y' v₀' hp)
  rw [hx] at s1
  have t1 : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖halfP (freeH 𝓕'.𝔅 L' hB' y' v₀') (upP p)‖ ≤ ε := fun _ h => tail_evP _ h
  refine ⟨fun i => (C'.P i).2 y', (ZSp.par v₀').2 y', fun i => e (C'.hf i y'), e (freeH 𝓕'.𝔅 L' hB' y' v₀'), ⟨_, s1, t1⟩, ?_, (he.tendsto _).comp (C'.hf_lim y'), fun p hp => ?_, ?_⟩
  · exact tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp C'.P_lim) y'
  · refine Eq.trans ?_ (he' _ _).symm
    exact IsAsym.rem_eq hinj (fun p hp => by rw [← hL _ hP]; exact mapOf_src 𝓕.𝔅 L v₀ d z₀ hP hp) (fun _ h => tail_rem _ _ _ _ _ h) s1 t1 hp
  · filter_upwards [link_end hs hD y'.2 hx hw hT hst, C'.eventually_goodDom C'.strFix_empty, C'.free] with i k1 G k2 a u ⟨Φ, h1, t, ht, ha⟩ p hp _
    have h4 := rdB_part hLr ht ha G (G.free_mem y'.2 hp) (fun h => polar_notMem_special 𝓕'.𝔅 m1 hp (.inl h)) (x₀ := src d z₀) (k1 Φ h1 p hp) (by
      rw [show ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart (src d z₀)) p from (hD y'.1 m1 _ (expPolar_mem_ball hp)).trans (by rw [hx]; rfl)]
      exact flo_polar 𝓕.𝔅 hB (src_mem_pts d z₀) hp)
    refine h4.trans ((k2 y' p hp).trans ?_)
    rw [frStd_dir L' hP' hd hγ', hLr.emb]
    exact congrArg _ (he' _ _).symm

/-- **All interface pairs on the chain which begins at a free puncture of `C'`.** -/
theorem hasIface_end (hβ : IsCutoff β) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hLr : LoopRestr L' L ε) (hm : ∀ y ∉ B'.punct, mapOf δ 𝓕'.𝔅 L' hB' v₀' y = mapOf δ 𝓕.𝔅 L hB v₀ (ε y)) (ho : ∀ y, B'.orbit y = B.orbit (ε y))
    (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) (hpos : ∀ᶠ i in l, ∀ z, 0 < C.rr z i) {T : Set (NodedSurface.sigma Y).S} (hs : C.StrFix T) (y' : FreePunct B') (hd : y'.1 ∈ B'.pos ↔ d = true) {z₀ : IfacePair B} (hP : B.orbit z₀.1.1 = some P) (hx : ε y'.1 = src d z₀)
    {w : List (Step B)} {y : (NodedSurface.sigma Y).S} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y) (hT : ∀ σ ∈ w, CylOn B T σ) (hst : C.IsStop d w y) {a₂ : ∀ i, (C.srf i).S → ℝ} {u₂ : ∀ i, (C.srf i).S → Q} (h : ∀ᶠ i in l, C.PartOn C' ε i (a₂ i) (u₂ i)) :
    ∀ σ ∈ w, C.HasIface a₂ u₂ σ.z := by
  obtain ⟨ci, c, g, g₀, h1, h2, h3, h5, h7⟩ := exists_form_end hD hLr hm ho hL hs y' hd hP hx hw hT hst
  intro σ hσ
  obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem hσ
  obtain ⟨m, hw₁, hw₂⟩ := hw.split
  have h8 : ∀ᶠ i in l, 0 ≤ (C.tot i w₁).1 := by
    have hl : ∀ᶠ i in l, ∀ z, 0 < C.rr z i → 0 ≤ C.len z i := by
      have := Fintype.ofFinite (IfacePair B)
      exact eventually_all.2 fun z => (C.eventually_len z 0).mono fun i h h' => (h h').le
    filter_upwards [hpos, hl] with i a b using (C.walkPt_add [] w₁ hw₁ (fun _ _ => a _) b).1
  refine C.hasIface_of_strand hβ hL hpos (x := src d z₀) hw h1 h2 h3 (ay := fun _ => 0) tendsto_const_nhds (R := fun i => 2 * ((C.tot i w₁).1 + C.len σ.z i + 2)) (ϑ := fun _ => 0) (Rb := fun i => (C.tot i w₁).1 + C.len σ.z i + 1) ?_ (.of_forall fun i => by linarith) ?_
    fun z hz p hp => by rw [← src_inj d hz]; exact h5 p hp
  · filter_upwards [h, h7] with i a b p hp hp'
    have h9 := WithTop.coe_lt_coe.1 hp'
    rw [glRem_zero hβ _ _ (by linarith)]
    exact b _ _ a p hp (WithTop.coe_lt_top _)
  · refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h8, C.eventually_len σ.z b, hpos] with i a b c
    have := b (c _)
    linarith

/-- **The free puncture at the end of a chain which begins at a free puncture of `C'`.** -/
theorem hasFree_end (hβ : IsCutoff β) (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hLr : LoopRestr L' L ε) (hm : ∀ y ∉ B'.punct, mapOf δ 𝓕'.𝔅 L' hB' v₀' y = mapOf δ 𝓕.𝔅 L hB v₀ (ε y)) (ho : ∀ y, B'.orbit y = B.orbit (ε y))
    (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) (hpos : ∀ᶠ i in l, ∀ z, 0 < C.rr z i) {T : Set (NodedSurface.sigma Y).S} (hs : C.StrFix T) (y' : FreePunct B') (hd : y'.1 ∈ B'.pos ↔ d = true) {z₀ : IfacePair B} (hP : B.orbit z₀.1.1 = some P) (hx : ε y'.1 = src d z₀)
    {w : List (Step B)} {y : FreePunct B} (hw : IsWalk 𝓕.𝔅 L v₀ d P γ (src d z₀) w y.1) (hT : ∀ σ ∈ w, CylOn B T σ) (hdy : y.1 ∈ B.pos ↔ d = true) (hne : w ≠ []) {a₂ : ∀ i, (C.srf i).S → ℝ} {u₂ : ∀ i, (C.srf i).S → Q}
    (h : ∀ᶠ i in l, C.PartOn C' ε i (a₂ i) (u₂ i)) : C.HasFree a₂ u₂ y := by
  obtain ⟨ci, c, g, g₀, h1, h2, h3, h5, h7⟩ := exists_form_end hD hLr hm ho hL hs y' hd hP hx hw hT (.free y.2 hdy)
  obtain ⟨τ, hτ, hτy⟩ : ∃ τ, IsCylStep 𝓕.𝔅 L v₀ d P γ τ ∧ τ.p = y.1 := by
    cases w with
    | nil => exact absurd rfl hne
    | cons σ w => exact hw.exists_last
  have hPy : B.orbit y.1 = some P := by rw [← hτy]; exact hτ.orbit_p
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have s1 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y.1) p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) ((ZSp.par v₀).2 y).1 ((ZSp.par v₀).2 y).2 p + halfP (freeH 𝓕.𝔅 L hB y v₀) (upP p) := fun p hp => by
    rw [← frStd_dir L hPy hdy (hL _ hPy)]; exact mapOf_free 𝓕.𝔅 L hB y v₀ hp
  have t1 : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖halfP (freeH 𝓕.𝔅 L hB y v₀) (upP p)‖ ≤ ε := fun _ h => tail_evP _ h
  -- the remainder of the limit vanishes, since the end lies on a trivial cylinder
  have h0 : freeH 𝓕.𝔅 L hB y v₀ = 0 := halfP_injective (funext fun z => by
    obtain ⟨p, hp, rfl, -⟩ := exists_upP z
    refine Eq.trans ?_ (halfP_zero_val _).symm
    obtain ⟨c, m, hm⟩ := hτ.map
    refine IsAsym.rem_eq hinj (R' := fun _ => 0) (c' := (c + sgn d * P.1.T * τ.e.1, m + sgnK d P.1.k * τ.e.2)) s1 t1 (fun p hp => ?_) (fun ε hε => ⟨0, le_rfl, fun p _ => by rw [norm_zero]; exact hε.le⟩) hp
    rw [← hτy, hτ.discs.up p hp, hm, add_comm p, stdEnd_add, add_zero])
  obtain ⟨ci', k1, k2⟩ := C.exists_strand_end hL hw h1 ⟨_, s1, t1⟩ h2
  obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ hPy.symm
  obtain ⟨q, q1, q2⟩ := exists_tail_forward (χ := fun _ _ => 1) (BddCuts.const (mult_of_const contDiff_const (a := 0) (b := 0) (c := 1) (d := 1) (fun _ _ => rfl) (fun _ _ => rfl) 3)) ((he.tendsto _).comp h3) (fun i => (C.tot i w).2) (C.tot_atTop hpos hw hne)
  refine ⟨ci', q, k1, by rw [h0]; exact q1, ?_⟩
  filter_upwards [k2, h7, h, hpos, q2] with i a1 a2 a3 a4 a5 p hp
  have h8 := (a1 fun _ _ => a4 _).2 _ _ _ _ (a2 _ _ a3) p hp (WithTop.coe_lt_top _)
  rw [C.rdB_eq (flo_polar 𝓕.𝔅 hB ((mem_pts_iff hB).2 (free_mem y.2)) hp)] at h8
  rw [h8, frStd_dir L hPy hdy (hL _ hPy), a5 p hp, one_smul]
  exact congrArg _ (he' _ _).symm

/-- **A free puncture of `C'` which is a free puncture of `C`.** -/
theorem hasFree_direct (hD : DiscRestr 𝓕'.𝔅 𝓕.𝔅 ε) (hLr : LoopRestr L' L ε) (hm : ∀ y ∉ B'.punct, mapOf δ 𝓕'.𝔅 L' hB' v₀' y = mapOf δ 𝓕.𝔅 L hB v₀ (ε y)) (ho : ∀ y, B'.orbit y = B.orbit (ε y))
    (hL : ∀ x, B.orbit x = some P → L.γ x = γ.1) (y' : FreePunct B') (y : FreePunct B) (hx : ε y'.1 = y.1) (hP : B.orbit y.1 = some P) (hd : y'.1 ∈ B'.pos ↔ d = true) (hdy : y.1 ∈ B.pos ↔ d = true) {a₂ : ∀ i, (C.srf i).S → ℝ} {u₂ : ∀ i, (C.srf i).S → Q}
    (h : ∀ᶠ i in l, C.PartOn C' ε i (a₂ i) (u₂ i)) : C.HasFree a₂ u₂ y := by
  have hP' : B'.orbit y'.1 = some P := by rw [ho, hx, hP]
  have hγ' : L'.γ y'.1 = γ.1 := by rw [hLr.γ, hx]; exact hL _ hP
  have hinj : Injective (L.emb ∘ γ.1) := L.embedding.injective.comp γ.2.inj
  have m1 := free_mem y'.2
  obtain ⟨e, he, he'⟩ := exists_cast_pos (N := N) δ (hP'.trans hP.symm)
  have s1 := atEnd_part (𝓕 := 𝓕) (𝓕' := 𝓕') (R := fun p => halfP (freeH 𝓕'.𝔅 L' hB' y' v₀') (upP p)) (c := (ZSp.par v₀').2 y') (γ := γ) (P := P) (d := d) hD hLr hm m1 (fun p hp => by
    rw [← frStd_dir L' hP' hd hγ']; exact mapOf_free 𝓕'.𝔅 L' hB' y' v₀' hp)
  rw [hx] at s1
  have t1 : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖halfP (freeH 𝓕'.𝔅 L' hB' y' v₀') (upP p)‖ ≤ ε := fun _ h => tail_evP _ h
  have s2 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → mapOf δ 𝓕.𝔅 L hB v₀ ((NodedSurface.sigma Y).polar (𝓕.𝔅.chart y.1) p) = stdEnd (loopR (L.emb ∘ γ.1)) (sgn d * P.1.T) (sgnK d P.1.k) ((ZSp.par v₀).2 y).1 ((ZSp.par v₀).2 y).2 p + halfP (freeH 𝓕.𝔅 L hB y v₀) (upP p) := fun p hp => by
    rw [← frStd_dir L hP hdy (hL _ hP)]; exact mapOf_free 𝓕.𝔅 L hB y v₀ hp
  have t2 : ∀ ε, 0 < ε → ∃ S, 0 ≤ S ∧ ∀ p : ℝ × ℝ, S ≤ p.1 → ‖halfP (freeH 𝓕.𝔅 L hB y v₀) (upP p)‖ ≤ ε := fun _ h => tail_evP _ h
  have h0 : freeH 𝓕.𝔅 L hB y v₀ = e (freeH 𝓕'.𝔅 L' hB' y' v₀') := halfP_injective (funext fun z => by
    obtain ⟨p, hp, rfl, -⟩ := exists_upP z
    exact (IsAsym.rem_eq hinj s2 t2 s1 t1 hp).trans (he' _ _).symm)
  obtain ⟨e1, j, e2⟩ := IsAsym.unique hinj ⟨_, s2, t2⟩ ⟨_, s1, t1⟩
  have t3 : Tendsto (fun i => (C'.P i).2 y' + ((0 : ℝ), (j : ℝ))) l (𝓝 ((ZSp.par v₀).2 y)) := by
    have h3 := (tendsto_pi_nhds.1 ((continuous_snd.tendsto _).comp C'.P_lim) y').add_const ((0 : ℝ), (j : ℝ))
    have e : (ZSp.par v₀).2 y = (ZSp.par v₀').2 y' + ((0 : ℝ), (j : ℝ)) := Prod.ext (by simp [e1]) (by simp [e2])
    rw [e]; exact h3
  refine ⟨_, fun i => e (C'.hf i y'), t3, by rw [h0]; exact (he.tendsto _).comp (C'.hf_lim y'), ?_⟩
  filter_upwards [C'.eventually_goodDom C'.strFix_empty, C.eventually_goodDom C.strFix_empty, C'.free, h] with i G G' k2 ⟨Φ, h1, t, ht, ha⟩ p hp
  have e3 : ε ((NodedSurface.sigma Y').polar (𝓕'.𝔅.chart y'.1) p) = (NodedSurface.sigma Y).polar (𝓕.𝔅.chart y.1) p := (hD y'.1 m1 _ (expPolar_mem_ball hp)).trans (by rw [hx]; rfl)
  have h2 := h1.proj _ (G.free_mem y'.2 hp) (by rw [e3]; exact G'.free_mem y.2 hp)
  rw [e3] at h2
  have h4 := rdB_part hLr ht ha G (G.free_mem y'.2 hp) (fun h => polar_notMem_special 𝓕'.𝔅 m1 hp (.inl h)) (x₀ := y.1) h2 (by
    rw [e3]; exact flo_polar 𝓕.𝔅 hB ((mem_pts_iff hB).2 (free_mem y.2)) hp)
  rw [C.rdB_eq (flo_polar 𝓕.𝔅 hB ((mem_pts_iff hB).2 (free_mem y.2)) hp)] at h4
  refine h4.trans ((k2 y' p hp).trans ?_)
  rw [frStd_dir L' hP' hd hγ', frStd_dir L hP hdy (hL _ hP), hLr.emb, Prod.fst_add, Prod.snd_add, add_zero, stdEnd_int]
  exact congrArg _ (he' _ _).symm

end FamConv

end SFT
