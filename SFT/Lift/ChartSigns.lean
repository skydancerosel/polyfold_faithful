import SFT.Lift.ReducedKernel
import SFT.Lift.SignCount
import SFT.Orientation.ProductKernel

/-!
# The signs of the operators read in a chart

Eliashberg–Givental–Hofer, *Introduction to Symplectic Field Theory* (arXiv math/0010059), 1.8; HWZ, *Polyfold and Fredholm Theory* (2021), Definitions 6.6.2, 9.3.8 and pp. 701-702.

Let `L : T_xX → W_x` be an operator of `Lin(f, x)`, let `S : T_zO → K_z` be the operator `L` in a chart point `p`, and let `o ∈ Or_x^f`. Then `o` gives a ray `ptOrient o` in `det S`.

* `mem_frames_iff`: vectors `v₁, …, v_n` of `ker L` are a positive frame of the oriented kernel if and only if `ptOrient o` is the ray of `(v₁ ∧ … ∧ v_n) ⊗ 1*`;
* **`isoSign_eq`**: for an isomorphism the sign is `(-1)^{isoExp}`, the comparison of `ptOrient o` with `1 ⊗ 1*`;
* **`outSign_eq_one_iff_kerLineOr`**, **`outSign_eq_pow`**: for an operator which is onto, with a kernel of dimension one, the sign is the comparison of `ptOrient o` with the ray of an outward vector of the kernel;
* **`outSign_eq_prod`**: the product formula for the signs follows from a formula for the orientations in the charts.
-/

universe u

set_option autoImplicit false
set_option maxSynthPendingDepth 3

open Set Function Topology Filter Module

noncomputable section

namespace Polyfold

namespace SBLocalization

open StrongBundle StrongRetr MPolyfold Linearization15 EpGroupoid SFT.Orientation TensorProduct

variable {A : SEP.{u}} {f : A.Obj → A.W}

/-- The orientation of the kernel of an operator which is onto, for the vector `(a₁ ∧ … ∧ a_n) ⊗ 1*`. -/
theorem surjRay_vec {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [NormedAddCommGroup V] [NormedSpace ℝ V] {T : FredholmOp E F} (hs : Surjective T.1) (j : E →L[ℝ] V) (hj : Injective j)
    {N : Submodule ℝ V} (hN : (LinearMap.ker (T.1 : E →ₗ[ℝ] F)).map (j : E →ₗ[ℝ] V) = N) {n : ℕ} {a : Fin n → Ker T} (ha : LinearIndependent ℝ a) (h1 : n = finrank ℝ (Ker T)) (h0 : 0 = finrank ℝ (Coker T)) {b : Fin n → N} (hb : ∀ i, b i = kerEquivOfMap T.1 j hj hN (a i))
    (hn : n = finrank ℝ N) (hb0 : wedge b hn ≠ 0) :
    surjRay hs j hj hN (rayOfNeZero ℝ _ (vec_ne_zero_of ha h1 (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker T))) h0)) = rayOfNeZero ℝ _ hb0 := by
  have e1 : detEquivOfSurjective hs (vec T a h1 (Fin.elim0 : Fin 0 → Coker T) h0) = wedge a h1 := by
    refine (detEquivOfSurjective_tmul hs _ _).trans ?_
    have e2 : dualVec (wedge (Fin.elim0 : Fin 0 → Coker T) h0) (emptyWedge _ (finrank_coker_of_surjective hs)) = 1 := dualVec_self finrank_maxPow (emptyWedge_ne_zero _ (finrank_coker_of_surjective hs))
    exact (congrArg (fun c : ℝ => c • wedge a h1) e2).trans (one_smul ℝ _)
  have e3 : maxPowEquiv (kerEquivOfMap T.1 j hj hN) (detEquivOfSurjective hs (vec T a h1 (Fin.elim0 : Fin 0 → Coker T) h0)) = wedge b hn := by
    rw [e1, maxPowEquiv_wedge]
    exact SFT.Orientation.wedge_congr (funext fun i => (hb i).symm) _ _
  unfold surjRay
  rw [Equiv.trans_apply]
  exact ray_congr e3 _ _

section Chart

variable {y : A.Obj} (hf : A.B.IsScFredholmSection f) (p : ChartPoint A.B y)

/-- An operator of `Lin(f, y)` in a chart point, as a Fredholm operator. -/
def ptOpr {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) : FredholmOp ↥p.T ↥p.K := ⟨S, p.isFredholm_of_mem_linSet hf S hS⟩

/-- The orientation of `det S` given by an orientation of `f`. -/
def ptOrient (o : p.Or f hf) {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) : Or (ptOpr hf p hS) := o.1 ⟨S, hS⟩

/-- **The positive frames of the kernel** of an operator which is onto. -/
theorem mem_frames_iff (o : p.Or f hf) {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f) (hs : Surjective S) [FiniteDimensional ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0))] {n : ℕ}
    (hn : finrank ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = n) {T : Set A.X.PObj.TangentSpace} {v : Fin n → A.X.PObj.TangentSpace} (hv : ∀ i, v i ∈ T)
    {a : Fin n → Ker (ptOpr hf p hS)} (ha : LinearIndependent ℝ a) (hav : ∀ i, ((a i).1 : p.c.φ.model.E 0) = chartVec p.c.isChart (v i)) (h1 : n = finrank ℝ (Ker (ptOpr hf p hS))) (h0 : 0 = finrank ℝ (Coker (ptOpr hf p hS))) :
    v ∈ chartFrames p.c.isChart T _ (p.orKerOrientation o hS hs rfl hn) ↔ ptOrient hf p o hS = rayOfNeZero ℝ _ (vec_ne_zero_of ha h1 (linearIndependent_empty_type (R := ℝ) (v := (Fin.elim0 : Fin 0 → Coker (ptOpr hf p hS)))) h0) := by
  let κ := kerEquivOfMap S p.T.subtypeL Subtype.val_injective (N := (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) rfl
  have hli : LinearIndependent ℝ fun i => κ (a i) := ha.map' κ.toLinearMap κ.ker
  let b : Basis (Fin n) ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) := Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])).ge
  have hb : ∀ i, b i = κ (a i) := fun i => Basis.mk_apply hli _ i
  rw [mem_chartFrames_iff_of_basis p.c.isChart _ hv b fun i => by rw [hb]; exact hav i, p.orientation_eq_orKerOrientation_iff o hS hs rfl hn b]
  have hr := (surjRay_vec (T := ptOpr hf p hS) hs p.T.subtypeL Subtype.val_injective (N := (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) rfl ha h1 h0 (b := fun i => (LinearEquiv.refl ℝ _) (b i)) hb (hn.symm.trans (LinearEquiv.refl ℝ _).finrank_eq) (wedge_equiv_ne_zero hn (LinearEquiv.refl ℝ _) b))
  constructor
  · intro h
    exact (surjRay hs p.T.subtypeL Subtype.val_injective rfl).injective ((show _ = _ from h).trans hr.symm)
  · intro h
    exact (congrArg (surjRay hs p.T.subtypeL Subtype.val_injective rfl) h).trans hr

end Chart

variable {x : A.X.PObj.Level 1} {L : A.X.PObj.tangentFiber x →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 x}} (hf : A.B.IsScFredholmSection f) (hys : A.X.PObj.levelVal 1 x ∈ A.X.PObj.smoothSet) (o : Orx f hf (A.X.PObj.levelVal 1 x) hys)
  {p : ChartPoint A.B (A.X.PObj.levelVal 1 x)} {S : ↥p.T →L[ℝ] ↥p.K} (hS : S ∈ p.linSet f)

/-- The tangent vectors at `x` which are in the kernel of `S`. -/
def kerTan (p : ChartPoint A.B (A.X.PObj.levelVal 1 x)) (S : ↥p.T →L[ℝ] ↥p.K) : Set A.X.PObj.TangentSpace :=
  {α | A.X.PObj.levelVal 1 (A.X.PObj.tangentProj α) = A.X.PObj.levelVal 1 x ∧ chartVec p.c.isChart α ∈ (LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)}

/-- The orientation of `det S` given by `o ∈ Or_x^f`. -/
def readOr : Or (ptOpr hf p hS) := ptOrient hf p ((orPt A.B _ hys).orTransfer p hf hys o) hS

theorem finrank_map_ker {k : ℕ} (h1 : k = finrank ℝ (Ker (ptOpr hf p hS))) : finrank ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = k :=
  ((Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq.symm).trans h1.symm

theorem linOr_eq_mk (hr : Reads p L S) (hs : Surjective S) [FiniteDimensional ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0))] {n : ℕ}
    (hn : finrank ℝ ↥((LinearMap.ker (S : ↥p.T →ₗ[ℝ] ↥p.K)).map (p.T.subtypeL : ↥p.T →ₗ[ℝ] p.c.φ.model.E 0)) = n) :
    linOr hf hys o L = ⟨n, kerTan p S,
      chartFrames p.c.isChart (kerTan p S) _ (p.orKerOrientation ((orPt A.B _ hys).orTransfer p hf hys o) hS hs rfl hn)⟩ := by
  rw [linOr_eq hf hys o p hS hr]
  exact (dif_pos hs).trans (orTangent_mk_congr hf p _ hS hs hn rfl).symm

/-- **The sign of an isomorphism in a chart** is the comparison with `1 ⊗ 1*`. -/
theorem isoSign_eq (hr : Reads p L S) (h : IsIso (ptOpr hf p hS)) : isoSign hf hys o L = (-1) ^ isoExp h (readOr hf hys o hS) := by
  classical
  have := p.finiteDimensional_of_mem_linSet hf hS rfl
  have hn := finrank_map_ker hf hS h.ker
  obtain ⟨α, hα⟩ := exists_chartVec_eq p rfl (0 : ↥p.T)
  have hne : (kerTan p S).Nonempty :=
    ⟨α.1, congrArg _ α.2, by rw [hα]; exact Submodule.zero_mem _⟩
  have key := mem_frames_iff hf p ((orPt A.B _ hys).orTransfer p hf hys o) hS h.2 hn
    (T := kerTan p S) (v := Fin.elim0)
    (fun i => i.elim0) (a := Fin.elim0) (linearIndependent_empty_type (R := ℝ)) (fun i => i.elim0) h.ker h.coker
  unfold isoSign zeroSign
  rw [linOr_eq_mk hf hys o hS hr h.2 hn, if_pos ⟨rfl, hne⟩]
  have h1 : ∀ O : Set (Fin 0 → A.X.PObj.TangentSpace), O.Nonempty ↔ Fin.elim0 ∈ O := fun O => ⟨fun ⟨a, ha⟩ => by rwa [Subsingleton.elim Fin.elim0 a], fun h => ⟨_, h⟩⟩
  unfold isoExp
  by_cases h2 : readOr hf hys o hS = unitOr h
  · rw [if_pos h2, if_pos ((h1 _).2 (key.2 h2)), pow_zero]
  · rw [if_neg h2, if_neg fun h3 => h2 (key.1 ((h1 _).1 h3)), pow_one]

/-- **The sign of an operator with a kernel of dimension one in a chart** is the comparison with the ray of an outward vector of the kernel. -/
theorem outSign_eq_one_iff_kerLineOr (hsec : A.B.HasScPlusSectionsThrough) (hr : Reads p L S) (hs : Surjective S) (h1 : 1 = finrank ℝ (Ker (ptOpr hf p hS))) (h0 : 0 = finrank ℝ (Coker (ptOpr hf p hS)))
    (hadm : A.X.PObj.IsBoundaryAdmissible (A.X.PObj.levelVal 1 x) (linOr hf hys o L)) {α : A.X.PObj.tangentFiber x} (hα : ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    {k : Ker (ptOpr hf p hS)} (hk : k ≠ 0) (hkα : (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart α.1) : outSign hf hys o L = 1 ↔ readOr hf hys o hS = kerLineOr h1 h0 hk := by
  have := p.finiteDimensional_of_mem_linSet hf hS rfl
  have hn := finrank_map_ker hf hS h1
  have e := linOr_eq_mk hf hys o hS hr hs hn
  have hO := isOrientedAt_linOr hf hys hsec o L
  rw [e] at hO hadm
  have hαT : α.1 ∈ kerTan p S :=
    ⟨congrArg _ α.2, by rw [← hkα]; exact ⟨k.1, k.2, rfl⟩⟩
  unfold outSign
  rw [e, bdSign_eq_one_iff (hO.resolve_right fun e1 => one_ne_zero (congrArg (fun g => g.dim) e1)) hadm hαT hα]
  exact mem_frames_iff hf p ((orPt A.B _ hys).orTransfer p hf hys o) hS hs hn (fun _ => hαT) (a := fun _ => k) (linearIndependent_unique_iff.2 hk) (fun _ => hkα) h1 h0

theorem outSign_eq_pow (hsec : A.B.HasScPlusSectionsThrough) (hr : Reads p L S) (hs : Surjective S) (h1 : 1 = finrank ℝ (Ker (ptOpr hf p hS))) (h0 : 0 = finrank ℝ (Coker (ptOpr hf p hS)))
    (hadm : A.X.PObj.IsBoundaryAdmissible (A.X.PObj.levelVal 1 x) (linOr hf hys o L)) {α : A.X.PObj.tangentFiber x} (hα : ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    {k : Ker (ptOpr hf p hS)} (hk : k ≠ 0) (hkα : (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart α.1) {m : ℕ} (hm : readOr hf hys o hS = sgn m (kerLineOr h1 h0 hk)) : outSign hf hys o L = (-1) ^ m := by
  have := p.finiteDimensional_of_mem_linSet hf hS rfl
  have key := outSign_eq_one_iff_kerLineOr hf hys o hS hsec hr hs h1 h0 hadm hα hk hkα
  have hd : (linOr hf hys o L).dim = 1 := by rw [linOr_eq_mk hf hys o hS hr hs (finrank_map_ker hf hS h1)]
  rcases Nat.even_or_odd m with hm' | hm'
  · rw [hm'.neg_one_pow]
    exact key.2 (hm.trans (sgn_of_even hm' _))
  · rw [hm'.neg_one_pow]
    refine (bdSign_eq_one_or_neg_one hd hadm).resolve_left fun h2 => ?_
    have h3 := (key.1 h2).symm.trans hm
    obtain ⟨j, rfl⟩ := hm'
    rw [add_comm, ← sgn_sgn, sgn_of_even (even_two_mul j)] at h3
    exact sgn_one_ne _ h3.symm

/-- **The product formula for the signs from the formula for the orientations.** Let `L` be an operator at `x` which is onto, with a kernel of dimension one that contains the outward vector `k`, and let `L_u`, `L_v` be isomorphisms at `x_u`, `x_v`. If in charts the orientation at `x` is
`(-1)^{1 + m} ε_u ε_v` times the ray of `k`, where `ε_u`, `ε_v` compare the orientations at `x_u`, `x_v` with `1 ⊗ 1*`, then `s(L) = - (-1)^m s(L_u) s(L_v)`. -/
theorem outSign_eq_prod (hsec : A.B.HasScPlusSectionsThrough) (hr : Reads p L S) (hs : Surjective S) (h1 : 1 = finrank ℝ (Ker (ptOpr hf p hS))) (h0 : 0 = finrank ℝ (Coker (ptOpr hf p hS)))
    (hadm : A.X.PObj.IsBoundaryAdmissible (A.X.PObj.levelVal 1 x) (linOr hf hys o L)) {α : A.X.PObj.tangentFiber x} (hα : ¬ A.X.PObj.IsInwardVec (A.X.PObj.levelVal 1 x) α.1)
    {k : Ker (ptOpr hf p hS)} (hk : k ≠ 0) (hkα : (k.1 : p.c.φ.model.E 0) = chartVec p.c.isChart α.1)
    {xu xv : A.X.PObj.Level 1} {Lu : A.X.PObj.tangentFiber xu →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 xu}} {Lv : A.X.PObj.tangentFiber xv →ₗ[ℝ] A.P ⁻¹' {A.X.PObj.levelVal 1 xv}}
    (hu : A.X.PObj.levelVal 1 xu ∈ A.X.PObj.smoothSet) (hv : A.X.PObj.levelVal 1 xv ∈ A.X.PObj.smoothSet) (ou : Orx f hf (A.X.PObj.levelVal 1 xu) hu) (ov : Orx f hf (A.X.PObj.levelVal 1 xv) hv)
    {pu : ChartPoint A.B (A.X.PObj.levelVal 1 xu)} {pv : ChartPoint A.B (A.X.PObj.levelVal 1 xv)} {Su : ↥pu.T →L[ℝ] ↥pu.K} {Sv : ↥pv.T →L[ℝ] ↥pv.K} (hSu : Su ∈ pu.linSet f) (hSv : Sv ∈ pv.linSet f)
    (hru : Reads pu Lu Su) (hrv : Reads pv Lv Sv) (iu : IsIso (ptOpr hf pu hSu)) (iv : IsIso (ptOpr hf pv hSv)) {m : ℕ}
    (hm : readOr hf hys o hS = sgn (1 + m + (isoExp iu (readOr hf hu ou hSu) + isoExp iv (readOr hf hv ov hSv))) (kerLineOr h1 h0 hk)) :
    outSign hf hys o L = -1 * (-1) ^ m * isoSign hf hu ou Lu * isoSign hf hv ov Lv := by
  rw [outSign_eq_pow hf hys o hS hsec hr hs h1 h0 hadm hα hk hkα hm, isoSign_eq hf hu ou hSu hru iu, isoSign_eq hf hv ov hSv hrv iv, pow_add, pow_add, pow_add, pow_one]
  ring

end SBLocalization

end Polyfold
