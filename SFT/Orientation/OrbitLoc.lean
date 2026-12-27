import SFT.Orientation.MapOr
import SFT.Orientation.LocalGlue

/-!
# Orbit data and frames at the free ends of a glued surface

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §15 and §18.3.

A holomorphic map `τ` from an open part of `X'` to `X` identifies the punctures of `X'` with some of the punctures of `X` (`FreeEnds`). On this part the maps `(a', u')` on `X'` and `(a, u)` on `X` differ by a locally constant function in the component in `ℝ`.

* `OrbitEndAt.loc`, `OrbitData.loc`: the coordinates at the punctures of `X`, composed with `τ`; the orbits, the parametrizations and the trivializations are the same.
* `EndFrames`: frames at the punctures for which `Λ` tends to the trivialization of the orbit. In comparison with `LimFrames` nothing is assumed on the inverse maps. **`EndFrames.mapOr_spec`**, **`EndFrames.eq_mapOr`**: they determine `mapOr`.
* `EndFrames.loc`: the frames composed with `τ`; **`EndFrames.ends_loc`**: the orientations of the ends are the same.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General
open SFT.Fredholm (Ambient SmLoop SumV sumCS sumSmLoop)

noncomputable section

local notation "S¹" => AddCircle (1 : ℝ)

namespace SFT

open EndSystem EndSystem.EndBundle SFT.Orientation SFT.Glue

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Type} [TopologicalSpace Q] [T2Space Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {X X' : NodedSurface} {W : EndSystem X} {W' : EndSystem X'} {n : ℕ} {H : StableHamiltonian E Q n} {J : H.CompatibleJ} {ι : Type} [Fintype ι] [DecidableEq ι] {Φ : Q → ι → ℝ} {𝒜 : Ambient J Φ}
  {a : X.S → ℝ} {u : X.S → Q} {a' : X'.S → ℝ} {u' : X'.S → Q} {h : W.IsSmoothCylMap J.Jtilde a u} {h' : W'.IsSmoothCylMap J.Jtilde a' u'} {ℓ m : ℕ}

/-! ## 1. The orbit data -/

section Loc

variable (s : SurfLoc (mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (mapTerm 𝒜 a' u')) {c : X.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∈ s.τ.source, y ∉ W'.pts → a' y = a (s.τ y) + c (s.τ y)) (hu : ∀ y ∈ s.τ.source, y ∉ W'.pts → u' y = u (s.τ y))

include hl ha hu in
/-- **An end over a periodic orbit**, composed with `τ`. -/
theorem OrbitEndAt.loc {x' : X'.S} {x : X.S} (hx : x' ∈ s.τ.source) (hτ : s.τ x' = x) (hW : x' ∈ W'.pts) {φ : OpenPartialHomeomorph X.S ℂ} {ε c₁ : ℝ} {P : PeriodicOrbit E Q} {γ : EmbeddedLoop E Q} (h₁ : OrbitEndAt W J a u x φ ε c₁ P γ) :
    OrbitEndAt W' J a' u' x' (s.τ.trans φ) ε (c₁ + c x) P γ := by
  have hw : ∀ m, W'.w m x' = W.w m x := fun m => (s.w m x' hx hW).trans (by rw [hτ])
  have h0 : ∀ᶠ y in 𝓝 x, y ∈ s.τ.target := s.τ.open_target.mem_nhds (hτ ▸ s.τ.map_source hx)
  have h2 : ∀ᶠ y in 𝓝 x, y ∈ s.τ.target ∧ c y = c x := h0.and (hl.eventually_eq x)
  obtain ⟨r, hr⟩ := h₁.end_.hol.exists_polar_mem ((EndSystem.eventually_ne_notMem (W := W) x).and (nhdsWithin_le_nhds h2))
  have key : ∀ p : ℝ × ℝ, r ≤ p.1 → a' (X'.polar (s.τ.trans φ) p) = a (X.polar φ p) + c x ∧ u' (X'.polar (s.τ.trans φ) p) = u (X.polar φ p) := fun p hp => by
    obtain ⟨-, h3, h4, h5⟩ := hr p hp
    have h6 := s.polar_eq (φ := φ) h4
    have h7 : X'.polar (s.τ.trans φ) p ∈ s.τ.source := s.τ.map_target h4
    have h8 : X'.polar (s.τ.trans φ) p ∉ W'.pts := fun h => h3 (h6 ▸ (s.pts _ h7).1 h)
    exact ⟨by rw [ha _ h7 h8, h6, h5], by rw [hu _ h7 h8, h6]⟩
  refine ⟨h₁.sign, h₁.reeb, h₁.mem, fun m => by rw [hw]; exact h₁.adm m, ⟨s.isHolChart h₁.end_.hol hx hτ, h₁.end_.smooth, h₁.end_.per, h₁.end_.eq, fun k m => ?_, fun f hf k m => ?_⟩⟩
  · rw [hw]
    refine (h₁.end_.a_cls k m).congr (s₁ := r) fun p hp => ?_
    rw [(key p hp).1]; ring
  · rw [hw]
    refine (h₁.end_.u_cls f hf k m).congr (s₁ := r) fun p hp => ?_
    rw [(key p hp).2]

namespace OrbitData

/-- **The data at the free ends**: the coordinates of the punctures of `X`, composed with `τ`. The orbits and their trivializations are the same. -/
def loc (e : FreeEnds s) (𝒪 : OrbitData W J a u) : OrbitData W' J a' u' where
  φ i := s.τ.trans (𝒪.φ (e.f i))
  ε i := 𝒪.ε (e.f i)
  c i := 𝒪.c (e.f i) + c (e.f i).1
  P i := 𝒪.P (e.f i)
  γ i := 𝒪.γ (e.f i)
  end_ i := (𝒪.end_ (e.f i)).loc s hl ha hu (e.mem i) (e.eq i) (Or.inl i.2)
  ψ i := 𝒪.ψ (e.f i)
  hψ i := 𝒪.hψ (e.f i)

theorem Uses.loc (e : FreeEnds s) {𝒪 : OrbitData W J a u} {d : WeightSelector J} {k : ℕ} {𝔉 : OrbitFrames d k} (hU : 𝒪.Uses 𝔉 m) : (𝒪.loc s hl ha hu e).Uses 𝔉 m :=
  ⟨fun i => hU.ψ_eq _, fun i => (hU.w_eq _).trans ((s.w m i.1 (e.mem i) (Or.inl i.2)).trans (by rw [e.eq i])).symm⟩

end OrbitData

end Loc

namespace Orientation

/-! ## 2. Frames with one limit -/

variable (𝒜 h) in
/-- **Frames at the punctures for which `Λ` tends to the trivialization of the orbit.** -/
structure EndFrames (𝒪 : OrbitData W J a u) where
  Θ : ∀ _ : W.Γ, (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)
  at_x : ∀ x, (Θ x).x = x.1
  mem : ∀ x, (Θ x).x ∈ (Θ x).U
  cx : ∀ x, (Θ x).J₀ = sumCS (stdCS (n - 1))
  loop : ∀ x, (Θ x).loop = 𝒪.loop x
  chart : ∀ x, (Θ x).φ = 𝒪.φ x
  limG : ∀ x k m, P1WiEnd k (W.w m (Θ x).x) fun p => (Θ x).Λ (X.polar (Θ x).φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)

namespace EndFrames

variable {𝒪 : OrbitData W J a u}

/-- The frames with both limits are examples. -/
def ofLim (L : LimFrames 𝒜 h 𝒪) : EndFrames 𝒜 h 𝒪 := ⟨L.Θ, L.at_x, L.mem, L.cx, L.loop, L.chart, L.limG⟩

/-- **Frames with prescribed values at some punctures.** -/
theorem exists_with (S : Set W.Γ) (Θ : ∀ x ∈ S, (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u)) (h1 : ∀ x hx, (Θ x hx).x = x.1) (h2 : ∀ x hx, (Θ x hx).x ∈ (Θ x hx).U) (h3 : ∀ x hx, (Θ x hx).J₀ = sumCS (stdCS (n - 1)))
    (h4 : ∀ x hx, (Θ x hx).loop = 𝒪.loop x) (h5 : ∀ x hx, (Θ x hx).φ = 𝒪.φ x) (h6 : ∀ x hx k m, P1WiEnd k (W.w m (Θ x hx).x) fun p => (Θ x hx).Λ (X.polar (Θ x hx).φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) :
    ∃ L : EndFrames 𝒜 h 𝒪, ∀ x hx, L.Θ x = Θ x hx := by
  classical
  obtain ⟨L₀⟩ := LimFrames.nonempty 𝒜 h 𝒪
  have key : ∀ x, ∃ Ψ : (mapBundle 𝒜 h).Frame (SumV (GWMemoir.StdE (n - 1))) (mapTerm 𝒜 a u), (Ψ.x = x.1 ∧ Ψ.x ∈ Ψ.U ∧ Ψ.J₀ = sumCS (stdCS (n - 1)) ∧ Ψ.loop = 𝒪.loop x ∧ Ψ.φ = 𝒪.φ x ∧
      ∀ k m, P1WiEnd k (W.w m Ψ.x) fun p => Ψ.Λ (X.polar Ψ.φ p) - oG 𝒜 (𝒪.P x) (𝒪.ψ x) (𝒪.sk x * p.2)) ∧ ∀ hx, Ψ = Θ x hx := fun x => by
    by_cases hx : x ∈ S
    · exact ⟨Θ x hx, ⟨h1 x hx, h2 x hx, h3 x hx, h4 x hx, h5 x hx, h6 x hx⟩, fun _ => rfl⟩
    · exact ⟨L₀.Θ x, ⟨L₀.at_x x, L₀.mem x, L₀.cx x, L₀.loop x, L₀.chart x, L₀.limG x⟩, fun hx' => (hx hx').elim⟩
  choose Ψ hΨ hΨ' using key
  exact ⟨⟨Ψ, fun x => (hΨ x).1, fun x => (hΨ x).2.1, fun x => (hΨ x).2.2.1, fun x => (hΨ x).2.2.2.1, fun x => (hΨ x).2.2.2.2.1, fun x => (hΨ x).2.2.2.2.2⟩, hΨ'⟩

variable (L : EndFrames 𝒜 h 𝒪) (L' : LimFrames 𝒜 h 𝒪)

/-- The frames. -/
def pf : (mapBundle 𝒜 h).PunctureFrames (mapTerm 𝒜 a u) := ⟨fun _ => SumV (GWMemoir.StdE (n - 1)), L.Θ, L.at_x, L.mem⟩

/-- The identity of the fibres, for the two systems of frames. -/
def iso : EndIso L.pf L'.pf where
  γ _ := .refl ℝ _
  chart x := (L'.chart x).trans (L.chart x).symm
  cx x v := by
    change (L.Θ x).J₀.J v = (L'.Θ x).J₀.J v
    rw [L.cx, L'.cx]
  loop x t v := by
    change (L.Θ x).loop.1 t v = (L'.Θ x).loop.1 t v
    rw [L.loop, L'.loop]

theorem lim_iso : (L.iso L').Lim (BunMap.one (isMatched_mapBundle 𝒜 h)) := fun x k m =>
  lim_inFrames_one (isMatched_mapBundle 𝒜 h) (Φ := L.Θ x) (Φ' := L'.Θ x) ((L'.chart x).trans (L.chart x).symm) ((L'.at_x x).trans (L.at_x x).symm) (Or.inl (L.at_x x ▸ x.2)) (L.mem x)
    (LimFrames.smooth_rate (contDiff_oG (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (LimFrames.oG_per x) (LimFrames.smooth_rate (contDiff_oL (P := 𝒪.P x) (ψ := 𝒪.ψ x) 𝒜) (𝒪.sk x)) (LimFrames.oL_per x) (fun t v => oL_oG 𝒜 (𝒪.end_ x).reeb (𝒪.isFor x) _ v) (L.limG x)
    (fun k m => by have := L'.limL x k m; rwa [L'.at_x, L'.chart, ← L.at_x x, ← L.chart x] at this) k m

variable {d : WeightSelector J} {𝔉 : OrbitFrames d (ℓ + m)}

open Classical in
/-- The loop of the frame is the one of `𝔉`. -/
theorem loop_eq (hU : 𝒪.Uses 𝔉 m) (x : W.Γ) : 𝔉.endLoop (𝒪.ε x = 1) (𝒪.at_ x) = (L.pf.Φ x).loop := by
  obtain ⟨L₀⟩ := LimFrames.nonempty 𝒜 h 𝒪
  exact (L₀.loop_eq hU x).trans ((L₀.loop x).trans (L.loop x).symm)

open Classical in
/-- **The orientations of the ends**, from the orientations of the orbits. -/
def ends (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : EndOrs L.pf m ℓ := fun x =>
  endCast (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := (L.pf.Φ x).loop) m (L.pf.Φ x).gap) (L.cx x).symm (L.loop_eq hU x) ((hU.w_eq x).trans (by rw [L.pf.at_x])) (𝔉.endO (𝒪.ε x = 1) (𝒪.at_ x) hk)

/-- The parity of the operator at a puncture is the parity of the orbit. -/
theorem endPr_eq (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : endPr L.pf m ℓ = ptPr 𝒪 𝔉 := funext fun x => by
  classical
  rw [ptPr, ← 𝔉.par_endO (𝒪.ε x = 1) (𝒪.at_ x) hk]
  exact congrArg Nat.cast (par_endCast (k := ℓ + m) (𝔉.gapE (𝒪.ε x = 1) (𝒪.at_ x)) (capGap_frame (S := (L.pf.Φ x).loop) m (L.pf.Φ x).gap) (L.cx x).symm (L.loop_eq hU x) ((hU.w_eq x).trans (by rw [L.pf.at_x]))).symm

theorem ors_iso (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : (L.iso L').ors hℓ (L.ends hU hk) = L'.ends hU hk := funext fun x =>
  (glue_mapE_refl hk _ _ ((L.cx x).trans (L'.cx x).symm) ((L.loop x).trans (L'.loop x).symm) ((L.iso L').w_eq m x) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

section Main

variable [Fintype W.Γ] [DecidableEq W.Γ] (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) {l : List W.Γ} (hl : l.Nodup) (hl' : ∀ x, x ∈ l)

/-- **`mapOr` is the orientation for these frames**, and for all cut-off functions. -/
theorem mapOr_spec (𝒞 : Cuts L.pf (isMatched_mapBundle 𝒜 h) hℓ m) :
    IsSurfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse (mapOr 𝒜 h hℓ hU hl hl') := by
  obtain ⟨L'⟩ := LimFrames.nonempty 𝒜 h 𝒪
  obtain ⟨𝒞', -⟩ := exists_cuts (hB := isMatched_mapBundle 𝒜 h) (hℓ := hℓ) (m := m) (𝓕 := L'.pf) (N := fun _ => univ) fun _ => univ_mem
  obtain ⟨r, h1, -⟩ := exists_unique_surfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) (List.nodup_reverse.2 hl) fun x => List.mem_reverse.2 (hl' x)
  have h2 := IsSurfOr.tr (L.lim_iso L') (hA₁ := isZeroOrder_mapTerm 𝒜 h) (hE₁ := exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) 𝒞' h1
  have h3 : IsSurfOr 𝒞' (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L'.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse r :=
    Eq.mp (congrArg₂ (fun u r => IsSurfOr 𝒞' (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) u l.reverse r) (L.ors_iso L' hℓ hU (hℓ.trans (Nat.le_add_right ℓ m))) (tr_self _ _)) h2
  rw [← eq_mapOr 𝒜 h hℓ hU hl hl' L' 𝒞' h3]
  exact h1

/-- **Uniqueness.** -/
theorem eq_mapOr (𝒞 : Cuts L.pf (isMatched_mapBundle 𝒜 h) hℓ m) {r : Or (floorSec 𝒜 h 𝒪.hasOrbitEnds hℓ m)}
    (hr : IsSurfOr 𝒞 (isCxMatched_mapBundle 𝒜 h) (isZeroOrder_mapTerm 𝒜 h) (exists_mapFrame 𝒜 h 𝒪.hasOrbitEnds) (L.ends hU (hℓ.trans (Nat.le_add_right ℓ m))) l.reverse r) : r = mapOr 𝒜 h hℓ hU hl hl' :=
  hr.unique (L.mapOr_spec hℓ hU hl hl' 𝒞)

end Main

/-! ## 3. The frames at the free ends -/

section Loc

variable {s : SurfLoc (mapBundle 𝒜 h) (mapBundle 𝒜 h') (mapTerm 𝒜 a u) (mapTerm 𝒜 a' u')} {c : X.S → ℝ} (hl : IsLocallyConstant c) (ha : ∀ y ∈ s.τ.source, y ∉ W'.pts → a' y = a (s.τ y) + c (s.τ y)) (hu : ∀ y ∈ s.τ.source, y ∉ W'.pts → u' y = u (s.τ y)) (e : FreeEnds s)

/-- **The frames composed with `τ`.** -/
def loc : EndFrames 𝒜 h' (𝒪.loc s hl ha hu e) where
  Θ := (e.frames L.pf).Φ
  at_x := (e.frames L.pf).at_x
  mem := (e.frames L.pf).mem
  cx i := L.cx (e.f i)
  loop i := L.loop (e.f i)
  chart i := congrArg s.τ.trans (L.chart (e.f i))
  limG i k m := by
    have h1 := L.limG (e.f i) k m
    rw [s.w_eq (L.Θ (e.f i)) (e.mem i) (e.at_x L.pf i) (Or.inl (L.pf.mem_Γ _)) m] at h1
    obtain ⟨r, hr⟩ := (L.Θ (e.f i)).hφ.exists_polar_mem (nhdsWithin_le_nhds (s.τ.open_target.mem_nhds ((e.at_x L.pf i) ▸ s.τ.map_source (e.mem i))))
    refine h1.congr (s₁ := r) fun p hp => ?_
    change _ = (L.Θ (e.f i)).Λ (s.τ (X'.polar (s.τ.trans (L.Θ (e.f i)).φ) p)) - _
    rw [s.polar_eq (hr p hp).2]; rfl

/-- **The orientations of the free ends are the same.** -/
theorem ends_loc (hℓ : 2 ≤ ℓ) (hU : 𝒪.Uses 𝔉 m) (hk : 2 ≤ ℓ + m) : e.ends hℓ (L.ends hU hk) = (L.loc hl ha hu e).ends (hU.loc s hl ha hu e) hk := funext fun i =>
  (glue_mapE_refl hk _ _ rfl rfl (s.w_eq (L.Θ (e.f i)) (e.mem i) (e.at_x L.pf i) (Or.inl (L.pf.mem_Γ _)) m) _ _).trans (endCast_endCast _ _ _ _ _ _ _ _ _ _)

end Loc

end EndFrames

end Orientation

end SFT
