import GWMemoir.P1Kw21
import GWMemoir.P1Jc8

/-!
# The total bundle family for a compatible `J`

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Definition 3.9 and formula
(3.9), for the target `(S², J)`, with `ψ : (S², jStd) → (S², J)` biholomorphic.

* `P1zbB.push`: a bundle chart with forms over the objects `α`, as a bundle chart over the objects
  `ψ ∘ α` with the forms `dψ ∘ ζ`; `P1zbLoc.push`, `P1zbB.Good.push`;
* **`p1kwS_push`**, **`p1kwN_push`**: the images of the memoir's bundle charts for the pulled back
  data are the memoir's bundle charts for `J`;
* **`p1kwZ_bundles_J`**: the total family for every compatible `J`.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter TopologicalSpace Metric
open Polyfold Polyfold.GroupoidalCategory Polyfold.StrongBundle GWMemoir.Neck

noncomputable section

namespace GWMemoir

variable {J : AlmostComplexStructure E2 S2} (U : P1jcUnif J) (hJ : P1jcTame J)

/-! ## 1. The image of a bundle chart -/

/-- **A bundle chart of `W` as a bundle chart for `J`**: the objects `ψ ∘ α` and the forms
`dψ ∘ ζ`. -/
def P1zbB.push (A : P1zbB p1zfd) : P1zbB p1zfd :=
  { A with
    ob := fun q => p1hqPush U hJ (A.ob q)
    Rep := fun k ζ => A.Rep k ((p1ksPost U hJ (A.ob (A.p k))).symm ζ) }

lemma P1zbB.push_rep (A : P1zbB p1zfd) (k : A.K) (ξ : Form E2 (A.ob (A.p k)).dom) :
    (A.push U hJ).Rep k (p1ksPost U hJ (A.ob (A.p k)) ξ) ↔ A.Rep k ξ := by
  change A.Rep k ((p1ksPost U hJ (A.ob (A.p k))).symm (p1ksPost U hJ (A.ob (A.p k)) ξ)) ↔ _
  rw [LinearEquiv.symm_apply_apply]

lemma p1kw_iso_surj {α β : StableMap omS2 3 3 p1zfd}
    (g : (p1hqPush U hJ α).Iso (p1hqPush U hJ β)) : ∃ f : α.Iso β, p1ksIso U hJ f = g :=
  (U.isoEquiv hJ le_rfl p1hq_d_pos p1hq_d_le α β).surjective g

/-- **The comparison of two bundle charts passes to the images.** -/
theorem P1zbLocAt.push {A A' : P1zbB p1zfd} {q : A.O} {q' : A'.O} (h : P1zbLocAt A A' q q') :
    P1zbLocAt (A.push U hJ) (A'.push U hJ) q q' := by
  obtain ⟨V, V', τ, Θ, h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨V, V', τ, Θ, h1, h2, h3, fun x hx => (h4 x hx).map (p1ksIso U hJ), h5, fun k hk g => ?_⟩
  obtain ⟨f, rfl⟩ := p1kw_iso_surj U hJ g
  constructor
  · intro ζ hζ
    obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ (A.ob (A.p k))).surjective ζ
    have e := p1ksPost_pull U hJ f ξ
    exact (congrArg ((A'.push U hJ).Rep (Θ k)) e).mp
      ((A'.push_rep U hJ (Θ k) _).2 ((h6 k hk f).1 ξ ((A.push_rep U hJ k ξ).1 hζ)))
  · intro ζ hζ
    obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ (A'.ob (A'.p (Θ k)))).surjective ζ
    have e := p1ksPost_pull U hJ f.symm ξ
    exact (congrArg ((A.push U hJ).Rep k) e).mp
      ((A.push_rep U hJ k _).2 ((h6 k hk f).2 ξ ((A'.push_rep U hJ (Θ k) ξ).1 hζ)))

theorem P1zbLoc.push {A A' : P1zbB p1zfd} (h : P1zbLoc A A') :
    P1zbLoc (A.push U hJ) (A'.push U hJ) := fun q q' hi =>
  (h q q' ((p1ks_iso_iff U hJ _ _).1 hi)).push U hJ

/-- **The conditions on the forms pass to the image.** -/
theorem P1zbB.Good.push {A : P1zbB p1zfd} (h : A.Good) : (A.push U hJ).Good where
  ex k := by
    obtain ⟨ξ, hξ⟩ := h.ex k
    exact ⟨_, (A.push_rep U hJ k ξ).2 hξ⟩
  uniq k k' hk g ζ h1 h2 := by
    obtain ⟨f, rfl⟩ := p1kw_iso_surj U hJ g
    obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ (A.ob (A.p k))).surjective ζ
    exact h.uniq k k' hk f ξ ((A.push_rep U hJ k ξ).1 h1) ((A.push_rep U hJ k' _).1
      ((congrArg ((A.push U hJ).Rep k') (p1ksPost_pull U hJ f ξ)).mpr h2))
  rigid x g := by
    obtain ⟨f, rfl⟩ := p1kw_iso_surj U hJ g
    rw [h.rigid x f]; rfl
  inj x y hi := h.inj x y ((p1ks_iso_iff U hJ _ _).1 hi)

/-! ## 2. The memoir's bundle charts for `J` -/

variable {B : P1hiBase} {Q : P1hiExt B}

/-- **The memoir's bundle chart for `J` at the smooth map `ψ ∘ u` on `S²`**: the image of the chart
for the pulled back local addition and trivialisation has the forms `Γ(ψ u, dψ η) ∘ (dψ ∘ ξ)` along
the maps `L(ψ u, dψ η)`. -/
theorem p1kwS_push {L : LocalAddition E2 S2} (T : P1kwTrJ J L) (u : P1hsSm) {r R : ℝ} (hR : 0 < R)
    (hr : 0 < r) (τ : p1ggcO (p1hiCen u).C.W r → (p1hiFam (Q := Q) (.sm u R hR)).O)
    (hτ : Injective τ) (k : (p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.K)
    (ζ : Form E2 (((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.push U hJ).ob
      ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.p k)).dom) :
    ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.push U hJ).Rep k ζ ↔
      P1kwModJ U T (p1hiCen u).C (p1olbP (p1hiCen u).C.W (p1olbFb (p1hiCen u).C) r k).down.1
        (p1olbCo k) (((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.push U hJ).ob
          ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.p k)) ζ := by
  obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.ob
    ((p1kwSBd (Q := Q) (T.pull U) u hR hr τ hτ).toB.p k))).surjective ζ
  exact (P1zbB.push_rep U hJ _ k ξ).trans (p1kwModJ_iff U hJ T _ _ _ _ ξ).symm

/-- **The memoir's bundle chart for `J` at the smooth map `ψ ∘ u` with one node**: the image of the
chart for the pulled back data has the forms `Γ(⊕_a ψu, ⊕_a ψV) ⊕̂_a (dψ ∘ ξ)` along the maps
`⊕_a ψV`, `V = exp_u(Θη)`, glued in the chart `χ`. -/
theorem p1kwN_push {D : P1hfDat} (h : P1hiNok B D) (hc : P1hiNc B D.r) (hq : Q.QN D)
    (X : P1kwGJ J) (L : LocalAddition E2 S2) (u : twoSpheres.S → S2)
    (Θ : twoSpheres.S → E2 →L[ℝ] E2) (χ : OpenPartialHomeomorph S2 E2)
    (y₀ : (p1NEuSc (p1nb_isStdNeck B.CN) B.CN.δ B.CN.h0 B.CN.hmono (p1nb_dense B.CN)) 0) (S : ℝ)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hle : r ≤ D.r) (hs2 : s ≤ 1 / 2)
    (τ : p1kjON B (D.cut hr hs) → (p1hiFam (Q := Q) (.N D h hc hq)).O) (hτ : Injective τ)
    (k : (p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.K)
    (ζ : Form E2 (((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ
      hτ).toB.push U hJ).ob ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ
        hτ).toB.p k)).dom) :
    ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.push U hJ).Rep
      k ζ ↔
    P1kwRpJ U B.CN (p1nb_isStdNeck B.CN) (p1nb_dense B.CN) X D.A χ y₀ S (p1ncLN D.lab)
      (p1bgP (p1kwΦ B) k).down.1.1 (fun z => L.ex ⟨U.ψ (u z), p1jcD U.ψ (u z)
        (Θ z (p1kjEN B (p1bgP (p1kwΦ B) k) z))⟩) (p1bz8Vec k).1.down
      (((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.push U hJ).ob
        ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ hτ).toB.p k)) ζ := by
  obtain ⟨ξ, rfl⟩ := (p1ksPost U hJ ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs
    hle τ hτ).toB.ob ((p1kwNBd h hc hq (X.pull U) (U.pullL L) u Θ (U.pc χ) y₀ S hr hs hle τ
      hτ).toB.p k))).surjective ζ
  have ha : ‖(p1bgP (p1kwΦ B) k).down.1.1‖ < 1 / 2 :=
    (show ‖(p1bgP (p1kwΦ B) k).down.1.1‖ < s from (p1bgP (p1kwΦ B) k).down.2.2).trans_le hs2
  have e : (fun z => L.ex ⟨U.ψ (u z), p1jcD U.ψ (u z)
      (Θ z (p1kjEN B (p1bgP (p1kwΦ B) k) z))⟩) =
      fun z => U.ψ (p1kjM (U.pullL L) u Θ (p1kjEN B (p1bgP (p1kwΦ B) k)) z) :=
    funext fun z => (U.pullL_ex L _ _).symm
  rw [e]
  exact (P1zbB.push_rep U hJ _ k ξ).trans
    (p1kwRpJ_iff U hJ B.CN _ _ X D.A χ y₀ S (p1ncLN D.lab) ha _ _ _ ξ).symm

/-! ## 3. The total family -/

/-- **The bundle family for every compatible `J`.**  For every smooth `J` compatible with `ω` there
is a biholomorphic `ψ : (S², jStd) → (S², J)`, and for every such `ψ` the images under
`(α, ζ) ↦ (ψ ∘ α, dψ ∘ ζ)` of the charts of the total family of `GWMemoir.p1kwZ_bundles` are
strongly compatible, every vector represents a form, which determines it, and the section
represents `∂̄_J`; the bijection `[α] ↦ [ψ ∘ α]` of `Z` is a homeomorphism and an
sc-diffeomorphism in the charts.  By `GWMemoir.p1kwS_push` and `GWMemoir.p1kwN_push` the images of
the memoir's bundle charts for the pulled back data are the memoir's bundle charts for `J`. -/
theorem p1kwZ_bundles_J (hQ : P1kdEx Q) (J : AlmostComplexStructure E2 S2)
    (hJ : IsCompatible omS2 J) : Nonempty (P1jcUnif J) ∧ ∀ U : P1jcUnif J,
      (∀ a b, P1zbLoc ((p1kwTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ))
        ((p1kwTot B Q b).toB.push U ((p1jc_tame_iff J).2 hJ))) ∧
      (∀ a, ((p1kwTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).Good) ∧
      (∀ a x, ((p1kwTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).Rep ((p1kwTot B Q a).sec x)
        ((((p1kwTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).ob
          ((p1kwTot B Q a).toB.p ((p1kwTot B Q a).sec x))).dbar J)) ∧
      P1ksDiff U ((p1jc_tame_iff J).2 hJ) B Q := by
  obtain ⟨-, h1, h2, h3⟩ := p1kwZ_bundles (B := B) (Q := Q) hQ
  refine ⟨p1jc_exists_unif J, fun U => ⟨fun a b => (h1 a b).push U _, fun a => (h2 a).push U _,
    fun a x => ?_, p1ks_diff U _ hQ.nk⟩⟩
  have k := (P1zbB.push_rep U ((p1jc_tame_iff J).2 hJ) (p1kwTot B Q a).toB
    ((p1kwTot B Q a).sec x) _).2 (h3 a x)
  exact (congrArg (((p1kwTot B Q a).toB.push U ((p1jc_tame_iff J).2 hJ)).Rep
    ((p1kwTot B Q a).sec x)) (p1ksPost_dbar U ((p1jc_tame_iff J).2 hJ) _)).mp k

end GWMemoir
