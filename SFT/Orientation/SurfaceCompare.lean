import SFT.Orientation.SurfaceOr

/-!
# The orientation of an operator on a surface does not depend on the choices

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory*, §1.8; Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory*, §15.

`D = ∂̄ + A` and `D' = ∂̄ + A'` are operators on the sections of two bundles `B`, `B'` over a surface, with frames at the punctures with the same coordinates.

* `secs_flat`, `forms_flat`: an isomorphism `G : B → B'` which is constant in the frames, where the cut-off functions do not vanish, commutes with the exchange at a puncture.
* `EndIso`: isomorphisms `γ_x` of the fibres of the frames at the punctures, which commute with the complex structures and the loops; `EndIso.Lim`: `G` tends to `γ_x` at the puncture `x`.
* `IsSurfOr.cuts`: the orientation does not depend on the cut-off functions.
* **`IsSurfOr.compare`**: an isomorphism of bundles which tends to `γ_x` at the punctures takes the orientation of `D` for the orientations `u_x` of the ends to the orientation of `D'` for the orientations `γ_x u_x`.
* `IsSurfOr.tr`: other terms of order zero and other frames with the same limits.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open Set Function Filter Topology Metric Module Polyfold
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold.CylinderSobolev
open SFT.Fredholm (SmLoop)

noncomputable section

namespace SFT.Orientation

open EndSystem EndSystem.EndBundle EndSystem.EndBundle.Frame

variable {X : NodedSurface} {W : EndSystem X} {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] {B : W.EndBundle F} {B' : W.EndBundle F'} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {A' : X.S → F' →L[ℝ] E2 →L[ℝ] F'} {ℓ m : ℕ} {hB : B.IsMatched} {hB' : B'.IsMatched} {hℓ : 2 ≤ ℓ}

lemma two_le {ℓ : ℕ} (h : 2 ≤ ℓ) (m : ℕ) : 2 ≤ ℓ + m := h.trans (Nat.le_add_right ℓ m)

lemma two_le' {ℓ : ℕ} (h : 2 ≤ ℓ) (m : ℕ) : 2 ≤ ℓ + m + 1 := (two_le h m).trans (Nat.le_succ _)

/-! ## 1. One puncture -/

section One

variable {V V' : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V'] {Φ : B.Frame V A} {Φ' : B'.Frame V' A'} {γ : V ≃L[ℝ] V'} (g : BunMap B B')

/-- **The same cut-off functions for another frame** with the same coordinate. -/
def cutFor (C : Φ.EndCut) (Φ' : B'.Frame V' A') (hφ : Φ'.φ = Φ.φ) (hx : Φ'.x = Φ.x) (h : tsupport C.χ.χ ⊆ Φ'.U) : Φ'.EndCut :=
  ⟨⟨C.χ.χ, C.χ.smooth, h, C.χ.near⟩, C.c, C.smooth_c, C.near_c, C.sq, C.off, by rw [hx]; exact C.at_x, by rw [hφ]; exact C.ge⟩

variable {C : Φ.EndCut} {hφ : Φ'.φ = Φ.φ} {hx : Φ'.x = Φ.x} {hC : tsupport C.χ.χ ⊆ Φ'.U} (M : Φ.EndMaps C hB hℓ m) (M' : Φ'.EndMaps (cutFor C Φ' hφ hx hC) hB' hℓ m)

lemma cc_cutFor (p : ℝ × ℝ) : (cutFor C Φ' hφ hx hC).cc p = C.cc p := by
  by_cases hp : p ∈ EndBundle.cyl X Φ.φ (tsupport C.χ.χ)
  · have h1 : p ∈ EndBundle.cyl X Φ'.φ Φ'.U := by rw [hφ]; exact ⟨hp.1, hC hp.2⟩
    rw [C.cc_mem ⟨hp.1, C.χ.supp hp.2⟩, (cutFor C Φ' hφ hx hC).cc_mem h1, hφ]; rfl
  · have h1 : p ∉ EndBundle.cyl X Φ'.φ (tsupport (cutFor C Φ' hφ hx hC).χ.χ) := by rw [hφ]; exact hp
    rw [C.cc_notMem hp, (cutFor C Φ' hφ hx hC).cc_notMem h1]

variable (hfl : ∀ y ∈ tsupport C.χ.χ, y ∉ W.pts → g.inFrames Φ Φ' y = (γ : V →L[ℝ] V'))

include hfl in
lemma flat_frame {y : X.S} (hy : y ∈ tsupport C.χ.χ) (hW : y ∉ W.pts) (hy' : y ∈ Φ'.U) (v : V) : g.G y (Φ.Λ y v) = Φ'.Λ y (γ v) := by
  rw [← g.frame_inFrames Φ Φ' (C.χ.supp hy) hy' hW, hfl y hy hW]; rfl

include hfl in
lemma flat_frame' {y : X.S} (hy : y ∈ tsupport C.χ.χ) (hW : y ∉ W.pts) (v : F) (hv : B.P y v = v) : Φ'.Λ' y (g.G y v) = γ (Φ.Λ' y v) := by
  have h1 := congrArg (fun L : V →L[ℝ] V' => L (Φ.Λ' y v)) (hfl y hy hW)
  change Φ'.Λ' y (g.G y (Φ.Λ y (Φ.Λ' y v))) = _ at h1
  rw [Φ.proj y (C.χ.supp hy) hW, hv] at h1
  exact h1

include hfl in
/-- **A map which is constant near the puncture commutes with the exchange**, on the sections. -/
theorem secs_flat (e : W.w m Φ.x = W.w m Φ'.x) (v) :
    (g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) (M.spliceS.equiv v).1, mapE (show 2 ≤ ℓ + m + 1 by omega) γ e (W.w_pos m Φ.x).le (W.w_pos m Φ'.x).le (M.spliceS.equiv v).2) =
      M'.spliceS.equiv (g.secMap m hB hB' (hℓ.trans (Nat.le_succ ℓ)) v.1, mapE (show 2 ≤ ℓ + m + 1 by omega) γ e (W.w_pos m Φ.x).le (W.w_pos m Φ'.x).le v.2) := by
  have hk : 2 ≤ ℓ + m + 1 := by omega
  obtain ⟨h, u⟩ := v
  refine Prod.ext (BunMap.sev_ext fun y hy => ?_) (Mdl.val_injective hk fun p => ?_)
  · change sev hB' _ m y (g.secMap m hB hB' _ (M.cS h - M.eS u)) = sev hB' _ m y (M'.cS (g.secMap m hB hB' _ h) - M'.eS (mapE hk γ e _ _ u))
    rw [BunMap.secMap_apply, map_sub, map_sub, map_sub, M.cS_apply, M.eS_apply, M'.cS_apply, M'.eS_apply, BunMap.secMap_apply, map_smul]
    congr 1
    by_cases hs : y ∈ tsupport C.χ.χ
    · rw [push, push, pval_mapE, hφ, map_smul, flat_frame (C := C) g hfl hs hy (hC hs)]; rfl
    · rw [Φ.push_off C.χ hk _ hs, Φ'.push_off (cutFor C Φ' hφ hx hC).χ hk _ hs, map_zero]
  · change Mdl.val hk (mapE hk γ e _ _ (M.rS h + M.kS u)) p = Mdl.val hk (M'.rS (g.secMap m hB hB' _ h) + M'.kS (mapE hk γ e _ _ u)) p
    have a1 : Mdl.val hk (M.rS h + M.kS u) p = Mdl.val hk (M.rS h) p + Mdl.val hk (M.kS u) p := map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M'.rS (g.secMap m hB hB' _ h) + M'.kS (mapE hk γ e _ (W.w_pos m Φ'.x).le u)) p = Mdl.val hk (M'.rS (g.secMap m hB hB' _ h)) p + Mdl.val hk (M'.kS (mapE hk γ e _ _ u)) p := map_add (Mdl.valL hk p) _ _
    rw [val_mapE, a1, a2, map_add, M.rS_apply, M.kS_apply, M'.rS_apply, M'.kS_apply, val_mapE, cc_cutFor, map_smul]
    congr 1
    by_cases hp : p ∈ EndBundle.cyl X Φ.φ (tsupport C.χ.χ)
    · have hp' : p ∈ EndBundle.cyl X Φ'.φ (tsupport C.χ.χ) := by rw [hφ]; exact hp
      have hW : X.polar Φ.φ p ∉ W.pts := Φ.polar_notMem ⟨hp.1, C.χ.supp hp.2⟩
      rw [Φ.rd_mem hp, Φ'.rd_mem hp', hφ, BunMap.secMap_apply, map_smul, flat_frame' (C := C) g hfl hp.2 hW _ (sev_proj hB h _)]; rfl
    · have hp' : p ∉ EndBundle.cyl X Φ'.φ (tsupport C.χ.χ) := by rw [hφ]; exact hp
      rw [Φ.rd_notMem (fun y hy => by rw [C.chi_zero hy, zero_smul]) hp, Φ'.rd_notMem (fun y hy => by rw [show (cutFor C Φ' hφ hx hC).χ.χ y = 0 from C.chi_zero hy, zero_smul]) hp', map_zero]

include hfl in
/-- **A map which is constant near the puncture commutes with the exchange**, on the forms. -/
theorem forms_flat (e : W.w m Φ.x = W.w m Φ'.x) (v) :
    (g.formMap m hℓ (M.spliceF.equiv v).1, mapE (show 2 ≤ ℓ + m by omega) γ e (W.w_pos m Φ.x).le (W.w_pos m Φ'.x).le (M.spliceF.equiv v).2) =
      M'.spliceF.equiv (g.formMap m hℓ v.1, mapE (show 2 ≤ ℓ + m by omega) γ e (W.w_pos m Φ.x).le (W.w_pos m Φ'.x).le v.2) := by
  have hk : 2 ≤ ℓ + m := by omega
  obtain ⟨h, u⟩ := v
  refine Prod.ext (B'.ev_inj fun y => ?_) (Mdl.val_injective hk fun p => ?_)
  · by_cases hy : y ∈ W.pts
    · exact (ev_of_pt hy).trans (ev_of_pt hy).symm
    change B'.ev hℓ m y (g.formMap m hℓ (M.cF h - M.eF u)) = B'.ev hℓ m y (M'.cF (g.formMap m hℓ h) - M'.eF (mapE hk γ e _ _ u))
    by_cases hs : y ∈ tsupport C.χ.χ
    · refine Φ'.form_ext (B'.ev_mem_forms _).1 (B'.ev_mem_forms _).1 (hC hs) hy ?_
      have b1 : Φ'.pushF (cutFor C Φ' hφ hx hC).χ.χ hk (mapE hk γ e (W.w_pos m Φ.x).le (W.w_pos m Φ'.x).le u) y (X.ds Φ'.φ y) = _ := Φ'.pushF_ds _ hk _ (hC hs) hy
      have b2 : Φ.pushF C.χ.χ hk u y (X.ds Φ.φ y) = _ := Φ.pushF_ds C.χ hk u (C.χ.supp hs) hy
      rw [map_sub, map_sub, map_sub, BunMap.formMap_apply, BunMap.formMap_apply, M.cF_apply, M.eF_apply, M'.cF_apply, M'.eF_apply, BunMap.formMap_apply]
      simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply, map_smul, b1]
      rw [hφ, b2, push, push, pval_mapE, hφ, map_smul, flat_frame (C := C) g hfl hs hy (hC hs)]; rfl
    · rw [map_sub, map_sub, map_sub, BunMap.formMap_apply, BunMap.formMap_apply, M.cF_apply, M.eF_apply, M'.cF_apply, M'.eF_apply, BunMap.formMap_apply, Φ.pushF_off C.χ hk _ hs, Φ'.pushF_off (cutFor C Φ' hφ hx hC).χ hk _ hs, smul_zero,
        ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_smul, smul_zero]; rfl
  · change Mdl.val hk (mapE hk γ e _ _ (M.rF h + M.kF u)) p = Mdl.val hk (M'.rF (g.formMap m hℓ h) + M'.kF (mapE hk γ e _ _ u)) p
    have a1 : Mdl.val hk (M.rF h + M.kF u) p = Mdl.val hk (M.rF h) p + Mdl.val hk (M.kF u) p := map_add (Mdl.valL hk p) _ _
    have a2 : Mdl.val hk (M'.rF (g.formMap m hℓ h) + M'.kF (mapE hk γ e _ (W.w_pos m Φ'.x).le u)) p = Mdl.val hk (M'.rF (g.formMap m hℓ h)) p + Mdl.val hk (M'.kF (mapE hk γ e _ _ u)) p := map_add (Mdl.valL hk p) _ _
    rw [val_mapE, a1, a2, map_add, M.rF_apply, M.kF_apply, M'.rF_apply, M'.kF_apply, val_mapE, cc_cutFor, map_smul]
    congr 1
    by_cases hp : p ∈ EndBundle.cyl X Φ.φ (tsupport C.χ.χ)
    · have hp' : p ∈ EndBundle.cyl X Φ'.φ (tsupport C.χ.χ) := by rw [hφ]; exact hp
      have hW : X.polar Φ.φ p ∉ W.pts := Φ.polar_notMem ⟨hp.1, C.χ.supp hp.2⟩
      rw [Φ.rd_mem hp, Φ'.rd_mem hp', hφ, BunMap.formMap_apply, map_smul, ContinuousLinearMap.comp_apply, flat_frame' (C := C) g hfl hp.2 hW _ (BunMap.ev_P h hW _)]; rfl
    · have hp' : p ∉ EndBundle.cyl X Φ'.φ (tsupport C.χ.χ) := by rw [hφ]; exact hp
      rw [Φ.rd_notMem (fun y hy => by rw [C.chi_zero hy, mul_zero, zero_smul]) hp, Φ'.rd_notMem (fun y hy => by rw [show (cutFor C Φ' hφ hx hC).χ.χ y = 0 from C.chi_zero hy, mul_zero, zero_smul]) hp', map_zero]

end One

/-! ## 2. Isomorphisms of the frames -/

/-- **Isomorphisms of the fibres of two systems of frames** with the same coordinates at the punctures. -/
structure EndIso (𝓕 : B.PunctureFrames A) (𝓕' : B'.PunctureFrames A') where
  γ : ∀ x, 𝓕.V x ≃L[ℝ] 𝓕'.V x
  chart : ∀ x, (𝓕'.Φ x).φ = (𝓕.Φ x).φ
  cx : ∀ x v, γ x ((𝓕.Φ x).J₀.J v) = (𝓕'.Φ x).J₀.J (γ x v)
  loop : ∀ x t v, γ x ((𝓕.Φ x).S t v) = (𝓕'.Φ x).S t (γ x v)

namespace EndIso

/-- The identity. -/
def one (𝓕 : B.PunctureFrames A) : EndIso 𝓕 𝓕 := ⟨fun _ => .refl ℝ _, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

variable {𝓕 : B.PunctureFrames A} {𝓕' : B'.PunctureFrames A'} (e : EndIso 𝓕 𝓕')

include e in
lemma pt_eq (x : W.Γ) : (𝓕'.Φ x).x = (𝓕.Φ x).x := (𝓕'.at_x x).trans (𝓕.at_x x).symm

include e in
lemma w_eq (m : ℕ) (x : W.Γ) : W.w m (𝓕.Φ x).x = W.w m (𝓕'.Φ x).x := by rw [e.pt_eq x]

/-- **`G` tends to `γ_x` at the punctures.** -/
def Lim (g : BunMap B B') : Prop := ∀ x k m, P1WiEnd k (W.w m (𝓕.Φ x).x) fun p => g.inFrames (𝓕.Φ x) (𝓕'.Φ x) (X.polar (𝓕.Φ x).φ p) - (e.γ x : 𝓕.V x →L[ℝ] 𝓕'.V x)

/-- The operators of the ends correspond to each other. -/
theorem near_end (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (x : W.Γ) :
    Near (mapE (two_le' hℓ m) (e.γ x) (e.w_eq m x) (W.w_pos m _).le (W.w_pos m _).le) (mapE (two_le hℓ m) (e.γ x) (e.w_eq m x) (W.w_pos m _).le (W.w_pos m _).le)
      (capF (capGap_frame (S := (𝓕.Φ x).loop) m (𝓕.Φ x).gap) (ℓ + m)) (capF (capGap_frame (S := (𝓕'.Φ x).loop) m (𝓕'.Φ x).gap) (ℓ + m)) :=
  near_mapE (by omega) (e.w_eq m x) (e.cx x) (fun t v => e.loop x t v) _ _

/-- The same for the loops `0`. -/
theorem near_zero (m ℓ : ℕ) (hℓ : 2 ≤ ℓ) (x : W.Γ) :
    Near (mapE (two_le' hℓ m) (e.γ x) (e.w_eq m x) (W.w_pos m _).le (W.w_pos m _).le) (mapE (two_le hℓ m) (e.γ x) (e.w_eq m x) (W.w_pos m _).le (W.w_pos m _).le)
      (capF (capGap_frame (S := Mdl.zeroLoop (𝓕.V x)) m (𝓕.adm_zero x)) (ℓ + m)) (capF (capGap_frame (S := Mdl.zeroLoop (𝓕'.V x)) m (𝓕'.adm_zero x)) (ℓ + m)) :=
  near_mapE (by omega) (e.w_eq m x) (e.cx x) (fun _ _ => map_zero _) _ _

/-- **The orientations `γ_x u_x`** of the ends of the second system. -/
def ors (hℓ : 2 ≤ ℓ) (u : EndOrs 𝓕 m ℓ) : EndOrs 𝓕' m ℓ := fun x => glue (e.near_end m ℓ hℓ x) (u x)

lemma mapE_one {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {k : ℕ} {d : ℝ} (hk : 2 ≤ k) (h : d = d) (hd hd' : 0 ≤ d) (u : Mdl.Sp V k hd) : mapE hk (.refl ℝ V) h hd hd' u = u :=
  Mdl.val_injective hk fun p => by rw [val_mapE]; rfl

theorem ors_one (hℓ : 2 ≤ ℓ) (u : EndOrs 𝓕 m ℓ) : (one 𝓕).ors hℓ u = u := funext fun x =>
  (glue_congr ((one 𝓕).near_end m ℓ hℓ x) (near_id _) (fun v => mapE_one (two_le' hℓ m) rfl _ _ v) (fun v => mapE_one (two_le hℓ m) rfl _ _ v) (u x)).trans (glue_refl _ _)

/-- The identity tends to the identity. -/
theorem lim_one (hB : B.IsMatched) : (one 𝓕).Lim (BunMap.one hB) := fun x k m => by
  obtain ⟨s, hs⟩ := (𝓕.Φ x).exists_ge ((𝓕.Φ x).isOpen.mem_nhds (𝓕.mem x))
  refine (end_zero (W.w_pos m (𝓕.Φ x).x).le).congr (s₁ := s) fun p hp => ?_
  obtain ⟨-, h2, h3⟩ := hs p hp
  ext v
  change _ = (𝓕.Φ x).Λ' _ (B.P _ ((𝓕.Φ x).Λ _ v)) - v
  rw [(𝓕.Φ x).proj_frame h2 h3, (𝓕.Φ x).inv _ h2 h3, sub_self]; rfl

variable {e} {g : BunMap B B'}

/-- **The map takes the operators to each other**, up to compact operators. -/
theorem Lim.decays (hl : e.Lim g) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') : DecaysTo W (g.term A A') := BunMap.decays_of_punct hA hA' fun x hx => by
  have h1 := BunMap.decaysAt_term (g := g) (𝓕.Φ ⟨x, hx⟩) (𝓕'.Φ ⟨x, hx⟩) (e.chart _) (e.pt_eq _) hA hA' (𝓕.mem _) (𝓕'.mem _) (Or.inl (𝓕.mem_Γ _)) (hl _) fun t => ContinuousLinearMap.ext fun v => (e.loop _ t v).symm
  rwa [𝓕.at_x] at h1

variable [DecidableEq W.Γ] [Fintype W.Γ]

/-- The same for the operators with the loops `0` at some of the punctures. -/
theorem Lim.decays_term (hl : e.Lim g) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (𝒞 : Cuts 𝓕 hB hℓ m) (𝒞' : Cuts 𝓕' hB' hℓ m) (s : Finset W.Γ) : DecaysTo W (g.term (𝒞.term s) (𝒞'.term s)) :=
  BunMap.decays_of_punct (𝒞.isZeroOrder hA s) (𝒞'.isZeroOrder hA' s) fun x hx => by
    have h1 := BunMap.decaysAt_term (g := g) (𝒞.fr s ⟨x, hx⟩) (𝒞'.fr s ⟨x, hx⟩) (e.chart _) (e.pt_eq _) (𝒞.isZeroOrder hA s) (𝒞'.isZeroOrder hA' s) (𝓕.mem _) (𝓕'.mem _) (Or.inl (𝓕.mem_Γ _)) (hl _) fun t => ContinuousLinearMap.ext fun v => by
      by_cases hs : (⟨x, hx⟩ : W.Γ) ∈ s
      · simp only [Cuts.fr, Frame.withEnd, if_pos hs]; exact (e.loop _ t v).symm
      · simp only [Cuts.fr, Frame.withEnd, if_neg hs]; exact (map_zero (e.γ ⟨x, hx⟩)).symm
    have h2 : (𝒞.fr s ⟨x, hx⟩).x = x := 𝓕.at_x ⟨x, hx⟩
    rwa [h2] at h1

end EndIso

/-! ## 3. Other cut-off functions -/

variable [DecidableEq W.Γ] [Fintype W.Γ] {𝓕 : B.PunctureFrames A} {𝓕' : B'.PunctureFrames A'} {hA : B.IsZeroOrder A} {hE : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A U} {hA' : B'.IsZeroOrder A'} {hE' : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B' A' U}
  {h : IsCxMatched B} {h' : IsCxMatched B'} {l : List W.Γ}

lemma isInv_one (hB : B.IsMatched) : BunMap.IsInv (BunMap.one hB) (BunMap.one hB) := fun y _ _ hv => (congrArg (B.P y) hv).trans hv

/-- The identity as a map of sections. -/
lemma secE_one (i i') (v : (sec hB (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) m) : BunMap.secE m hB hB (g := BunMap.one hB) (g' := BunMap.one hB) i i' (hℓ.trans (Nat.le_succ ℓ)) v = v :=
  BunMap.sev_ext fun y _ => (BunMap.secMap_apply _ v y).trans (sev_proj hB v y)

lemma formE_one (i i') (v : (B.sp ℓ hℓ) m) : BunMap.formE m (g := BunMap.one hB) (g' := BunMap.one hB) i i' hℓ v = v :=
  BunMap.ev_ext fun y hy u => by
    change B.ev hℓ m y ((BunMap.one hB).formMap m hℓ v) u = _
    rw [BunMap.formMap_apply]; exact BunMap.ev_P v hy u

/-- Two terms of order zero with the same limits give operators which differ by a compact operator. -/
theorem cpt_of_decays {A₁ A₂ : X.S → F →L[ℝ] E2 →L[ℝ] F} (h1 : B.IsZeroOrder A₁) (h2 : B.IsZeroOrder A₂) (e1 e2) (hd : DecaysTo W ((BunMap.one hB).term A₁ A₂)) : Cpt (crF m hB hℓ h1 e1) (crF m hB hℓ h2 e2) :=
  (BunMap.near_crF (isInv_one hB) (isInv_one hB) h1 h2 e1 e2 hd).congr (A' := .refl ℝ _) (Γ' := .refl ℝ _) (secE_one (hℓ := hℓ) _ _) (formE_one (hℓ := hℓ) _ _)

theorem tr_surfCx (h : IsCxMatched B) {A₁ A₂ : X.S → F →L[ℝ] E2 →L[ℝ] F} (h1 : B.IsZeroOrder A₁) (h2 : B.IsZeroOrder A₂) (e1 e2) (hZ : ZeroEnds B A₁) (hZ' : ZeroEnds B A₂) (hc : Cpt (crF m hB hℓ h1 e1) (crF m hB hℓ h2 e2)) :
    SFT.Orientation.tr hc (surfCx m hB hℓ h h1 e1 hZ) = surfCx m hB hℓ h h2 e2 hZ' := tr_cplxOr hc _ _ _ _

/-- **The orientation does not depend on the cut-off functions.** -/
theorem IsSurfOr.cuts {𝒞 : Cuts 𝓕 hB hℓ m} {u : EndOrs 𝓕 m ℓ} {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE u l r) (𝒞' : Cuts 𝓕 hB hℓ m) : IsSurfOr 𝒞' h hA hE u l r := by
  have hT : ∀ s, Cpt ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞' hA hE).T s) := fun s => cpt_of_decays (𝒞.isZeroOrder hA s) (𝒞'.isZeroOrder hA s) (𝒞.hasFrame hE s) (𝒞'.hasFrame hE s) ((EndIso.lim_one hB).decays_term hA hA 𝒞 𝒞' s)
  have key := EndExchange.Glued.map (𝔬 := surfStart 𝒞 h hA hE u) (𝔬₁ := surfStart 𝒞' h hA hE u) (b := fun _ => .refl ℝ _) (b' := fun _ => .refl ℝ _) (fun s => near_refl (hT s)) (fun x => near_id _) (fun x => near_id _)
    ((glue_refl_eq_tr (hT ∅) _).trans (tr_surfCx h (𝒞.isZeroOrder hA ∅) (𝒞'.isZeroOrder hA ∅) (𝒞.hasFrame hE ∅) (𝒞'.hasFrame hE ∅) 𝒞.zeroEnds 𝒞'.zeroEnds (hT ∅))) (fun x => glue_refl _ _) (fun x => glue_refl _ _) (fun s s' x hx e q => by
      have hn : ∀ (C : (𝓕.Φ x).EndCut) (M : (𝓕.Φ x).EndMaps C hB hℓ m), Near M.spliceS.equiv M.spliceF.equiv (prodOp ((surfEx 𝒞 hA hE).T s) ((surfEx 𝒞 hA hE).U x)) (prodOp ((surfEx 𝒞' hA hE).T s') ((surfEx 𝒞' hA hE).Z x)) := fun C M =>
        ((𝒞.splice hA hE hx e M).near.trans ((near_refl (hT s')).sum (near_id _))).congr (fun _ => rfl) fun _ => rfl
      exact (glue_congr _ (hn _ (𝒞.M x)) (fun _ => rfl) (fun _ => rfl) q).trans ((glue_eq_of_cuts (𝓕.mem_Γ x) (𝓕.mem x) (𝒞.pos x) (𝒞'.pos x) (𝒞.M x) (𝒞'.M x) hn q).trans (glue_congr _ _ (fun _ => rfl) (fun _ => rfl) q))) hr
  rw [glue_refl_eq_tr (hT Finset.univ), tr_trans _ _ ((cpt_univ 𝒞 hA hE).trans (hT Finset.univ))] at key
  exact key

/-! ## 4. Isomorphisms which are constant near the punctures -/

variable {e : EndIso 𝓕 𝓕'} {g : BunMap B B'} {g' : BunMap B' B}

set_option maxHeartbeats 1600000 in
/-- The comparison for a map which is constant in the frames near the punctures. -/
theorem IsSurfOr.compare_flat (i : BunMap.IsInv g g') (i' : BunMap.IsInv g' g) (hl : e.Lim g) (hfl : ∀ x, ∀ᶠ y in 𝓝 (𝓕.Φ x).x, y ∉ W.pts → g.inFrames (𝓕.Φ x) (𝓕'.Φ x) y = (e.γ x : 𝓕.V x →L[ℝ] 𝓕'.V x)) {𝒞 : Cuts 𝓕 hB hℓ m} {𝒞' : Cuts 𝓕' hB' hℓ m} {u : EndOrs 𝓕 m ℓ}
    {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE u l r) : IsSurfOr 𝒞' h' hA' hE' (e.ors hℓ u) l (glue (BunMap.near_crF (hB' := hB') i i' hA hA' hE hE' (hl.decays hA hA')) r) := by
  obtain ⟨𝒞₁, h1⟩ := exists_cuts (hB := hB) (hℓ := hℓ) (m := m) (𝓕 := 𝓕) (N := fun x => {y | y ∉ W.pts → g.inFrames (𝓕.Φ x) (𝓕'.Φ x) y = (e.γ x : 𝓕.V x →L[ℝ] 𝓕'.V x)} ∩ (𝓕'.Φ x).U) fun x => by
    rw [← 𝓕.at_x]; exact Filter.inter_mem (hfl x) ((𝓕'.Φ x).isOpen.mem_nhds (e.pt_eq x ▸ 𝓕'.mem x))
  let C' : ∀ x, (𝓕'.Φ x).EndCut := fun x => cutFor (𝒞₁.C x) (𝓕'.Φ x) (e.chart x) (e.pt_eq x) fun y hy => ((h1 x).2 hy).2
  let 𝒞₂ : Cuts 𝓕' hB' hℓ m := ⟨𝒞'.χ, 𝒞'.one, C', fun x => ((𝓕'.Φ x).nonempty_endMaps (C' x) hB' hℓ m (𝓕'.mem_Γ x) (𝓕'.mem x)).some, 𝒞₁.pos, 𝒞₁.disj⟩
  have hT : ∀ s, Near (BunMap.secE m hB hB' i i' (hℓ.trans (Nat.le_succ ℓ))) (BunMap.formE m i i' hℓ) ((surfEx 𝒞₁ hA hE).T s) ((surfEx 𝒞₂ hA' hE').T s) := fun s => BunMap.near_crF i i' (𝒞₁.isZeroOrder hA s) (𝒞₂.isZeroOrder hA' s) (𝒞₁.hasFrame hE s) (𝒞₂.hasFrame hE' s) (hl.decays_term hA hA' 𝒞₁ 𝒞₂ s)
  have key := EndExchange.Glued.map (𝔬 := surfStart 𝒞₁ h hA hE u) (𝔬₁ := surfStart 𝒞₂ h' hA' hE' (e.ors hℓ u)) hT (e.near_end m ℓ hℓ) (e.near_zero m ℓ hℓ) (glue_surfCx i i' h h' (𝒞₁.isZeroOrder hA ∅) (𝒞₂.isZeroOrder hA' ∅) (𝒞₁.hasFrame hE ∅) (𝒞₂.hasFrame hE' ∅) 𝒞₁.zeroEnds 𝒞₂.zeroEnds (hl.decays_term hA hA' 𝒞₁ 𝒞₂ ∅)) (fun _ => rfl)
    (fun x => glue_mapE_zeroOr (by omega) (e.w_eq m x) (e.cx x) _ _ _) (fun s s' x hx e₁ q => glue_congr _ _
      (fun v => secs_flat (hφ := e.chart x) (hx := e.pt_eq x) g (𝒞₁.M x) (𝒞₂.M x) (fun y hy => ((h1 x).2 hy).1) (e.w_eq m x) v) (fun v => forms_flat (hφ := e.chart x) (hx := e.pt_eq x) g (𝒞₁.M x) (𝒞₂.M x) (fun y hy => ((h1 x).2 hy).1) (e.w_eq m x) v) q) (hr.cuts 𝒞₁)
  refine IsSurfOr.cuts (𝒞 := 𝒞₂) ?_ 𝒞'
  have k' := (near_refl (cpt_univ 𝒞₁ hA hE)).trans (hT Finset.univ)
  have k : Near (BunMap.secE m hB hB' i i' (hℓ.trans (Nat.le_succ ℓ))) (BunMap.formE m i i' hℓ) (crF m hB hℓ hA hE) ((surfEx 𝒞₂ hA' hE').T Finset.univ) := k'.congr (fun _ => rfl) fun _ => rfl
  have N := BunMap.near_crF (hB := hB) (hB' := hB') (hℓ := hℓ) (m := m) i i' hA hA' hE hE' (hl.decays hA hA')
  have k'' := N.trans (near_refl (cpt_univ 𝒞₂ hA' hE'))
  have e1 : glue (hT Finset.univ) (SFT.Orientation.tr (cpt_univ 𝒞₁ hA hE) r) = glue k r := by
    rw [← glue_refl_eq_tr (cpt_univ 𝒞₁ hA hE)]
    exact (glue_glue _ _ k' r).trans (glue_congr k' k (fun _ => rfl) (fun _ => rfl) r)
  have e2 : SFT.Orientation.tr (cpt_univ 𝒞₂ hA' hE') (glue N r) = glue k r := by
    rw [← glue_refl_eq_tr (cpt_univ 𝒞₂ hA' hE')]
    exact (glue_glue _ _ k'' r).trans (glue_congr k'' k (fun _ => rfl) (fun _ => rfl) r)
  exact Eq.mpr (congrArg (EndExchange.Glued _ _ _) e2) (Eq.mp (congrArg (EndExchange.Glued _ _ _) e1) key)

/-! ## 5. The comparison -/

/-- A map which tends to `γ` can be made constant at the punctures of `s`. -/
theorem exists_flat_all (i : BunMap.IsInv g g') (i' : BunMap.IsInv g' g) (hl : e.Lim g) (hA : B.IsZeroOrder A) (hA' : B'.IsZeroOrder A') (s : Finset W.Γ) :
    ∃ (q : BunMap B B') (q' : BunMap B' B) (j : BunMap.IsInv q q') (j' : BunMap.IsInv q' q) (hl' : e.Lim q), (∀ x ∈ s, ∀ᶠ y in 𝓝 (𝓕.Φ x).x, y ∉ W.pts → q.inFrames (𝓕.Φ x) (𝓕'.Φ x) y = (e.γ x : 𝓕.V x →L[ℝ] 𝓕'.V x)) ∧
      ∀ (hE hE') (r : Or (crF m hB hℓ hA hE)), glue (BunMap.near_crF (hB' := hB') i i' hA hA' hE hE' (hl.decays hA hA')) r = glue (BunMap.near_crF (hB' := hB') j j' hA hA' hE hE' (hl'.decays hA hA')) r := by
  induction s using Finset.induction_on with
  | empty => exact ⟨g, g', i, i', hl, fun x hx => absurd hx (Finset.notMem_empty x), fun _ _ _ => rfl⟩
  | insert x s hx ih =>
    obtain ⟨q, q', j, j', hl', h1, h2⟩ := ih
    obtain ⟨q₁, q₁', j₁, j₁', hd, k1, k2, k3⟩ := BunMap.exists_flat (hB := hB) (hB' := hB') (hℓ := hℓ) (m := m) j j' (𝓕.Φ x) (𝓕'.Φ x) (e.chart x) (e.pt_eq x) (𝓕.mem x) (𝓕'.mem x) (𝓕.mem_Γ x) (e.γ x) (e.cx x) (e.loop x) (hl' x) hA hA' (hl'.decays hA hA')
    have k4 : ∀ z : W.Γ, z ≠ x → ∀ᶠ y in 𝓝 (𝓕.Φ z).x, q₁.G y = q.G y := fun z hz => k2 _ (Or.inl (𝓕.mem_Γ z)) fun h => hz (Subtype.ext (by rw [← 𝓕.at_x z, ← 𝓕.at_x x, h]))
    refine ⟨q₁, q₁', j₁, j₁', fun z k m => ?_, fun z hz => ?_, fun hE hE' r => (h2 hE hE' r).trans (k3 hE hE' r)⟩
    · by_cases hzx : z = x
      · subst hzx
        obtain ⟨t, ht⟩ := (𝓕.Φ z).exists_ge k1
        exact (end_zero (W.w_pos m (𝓕.Φ z).x).le).congr (s₁ := t) fun p hp => by rw [(ht p hp).2.1 (ht p hp).2.2, sub_self]
      · obtain ⟨t, ht⟩ := (𝓕.Φ z).exists_ge (k4 z hzx)
        exact (hl' z k m).congr (s₁ := t) fun p hp => by rw [BunMap.inFrames, BunMap.inFrames, show q₁.G _ = q.G _ from (ht p hp).2.1]
    · by_cases hzx : z = x
      · subst hzx; exact k1
      · filter_upwards [k4 z hzx, h1 z ((Finset.mem_insert.1 hz).resolve_left hzx)] with y hy hy' hW
        rw [← hy' hW, BunMap.inFrames, BunMap.inFrames, hy]

/-- **Isomorphisms of bundles preserve the orientations.** `G : B → B'` tends at the punctures to the isomorphisms `γ_x` of the frames. Then it takes the orientation of `D` for the orientations `u_x` of the ends to the orientation of `D'` for the orientations `γ_x u_x`. The cut-off functions for `D` and `D'` are arbitrary. -/
theorem IsSurfOr.compare (i : BunMap.IsInv g g') (i' : BunMap.IsInv g' g) (hl : e.Lim g) {𝒞 : Cuts 𝓕 hB hℓ m} (𝒞' : Cuts 𝓕' hB' hℓ m) {u : EndOrs 𝓕 m ℓ} {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE u l r) :
    IsSurfOr 𝒞' h' hA' hE' (e.ors hℓ u) l (glue (BunMap.near_crF (hB' := hB') i i' hA hA' hE hE' (hl.decays hA hA')) r) := by
  obtain ⟨q, q', j, j', hl', h1, h2⟩ := exists_flat_all (hB := hB) (hB' := hB') (hℓ := hℓ) (m := m) i i' hl hA hA' Finset.univ
  rw [h2]
  exact hr.compare_flat j j' hl' fun x => h1 x (Finset.mem_univ x)

/-- **Other frames and other terms of order zero with the same limits** at the punctures: the orientations correspond to each other under the compact perturbation. So the orientation does not depend on the frames away from the punctures, and on the term on compact parts. -/
theorem IsSurfOr.tr {A₁ : X.S → F →L[ℝ] E2 →L[ℝ] F} {𝓕₁ : B.PunctureFrames A₁} {e : EndIso 𝓕 𝓕₁} (hl : e.Lim (BunMap.one hB)) {hA₁ : B.IsZeroOrder A₁} {hE₁ : ∀ x ∈ W.pts, ∃ U, x ∈ U ∧ HasFrame B A₁ U} {𝒞 : Cuts 𝓕 hB hℓ m} (𝒞₁ : Cuts 𝓕₁ hB hℓ m) {u : EndOrs 𝓕 m ℓ}
    {r : Or (crF m hB hℓ hA hE)} (hr : IsSurfOr 𝒞 h hA hE u l r) : IsSurfOr 𝒞₁ h hA₁ hE₁ (e.ors hℓ u) l (SFT.Orientation.tr (cpt_of_decays hA hA₁ hE hE₁ (hl.decays hA hA₁)) r) := by
  rw [← glue_refl_eq_tr, glue_congr _ (BunMap.near_crF (isInv_one hB) (isInv_one hB) hA hA₁ hE hE₁ (hl.decays hA hA₁)) (fun v => (secE_one (hℓ := hℓ) _ _ v).symm) fun v => (formE_one (hℓ := hℓ) _ _ v).symm]
  exact hr.compare _ _ hl 𝒞₁

end SFT.Orientation
