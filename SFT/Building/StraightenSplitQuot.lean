import SFT.Building.StraightenSplitFree
import SFT.Building.StraightenSplitGlued

/-!
# Decomposition of glued surfaces, 11: gluing in two steps, with cylinders and free ends

Source: Eliashberg–Givental–Hofer, *Introduction to symplectic field theory*, 1.6; Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, *Compactness results in symplectic field theory*, 4 and 7.

`Θ : S → T` is a gluing at all pairs of ends, `π : S → S'` the gluing at the pairs in `B`.

* **`exists_quot_free`**: `Θ = Θ' ∘ π`, with the discs of `S'` also at the ends `F` which are not glued.
* `CylHypFree.push`: cylinders which do not meet the discs in `B` are cylinders in `S'`.
* **`exists_split_free`**: the cylinders are removed from `S'`; all hypotheses are conditions on `S`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology Metric

noncomputable section

namespace SFT

variable {S S' T E ι : Type} [TopologicalSpace S] [TopologicalSpace S'] {r : ℝ} {U : Set S} {U' : Set S'} {𝔇 : EndDiscs S E} {𝔓 : EndPairs E} {Θ : S → T} {R : Set T} {B F : Set E} {π : S → S'} {pt : E → S}

/-- The centres of the discs with the constant `0`, and the centres of the free discs, lie in the domain. -/
theorem EndPairs.pt_mem_dom (hD : 𝔇.IsDiscs U (𝔓.A ∪ F)) (hc : 𝔇.IsCentre (𝔓.A ∪ F) pt) {e : E} (he : e ∈ 𝔓.A ∪ F) (h0 : e ∈ 𝔓.A → 𝔓.c e = 0) : pt e ∈ 𝔓.dom 𝔇 r U :=
  ⟨hD.sub e he (hc.mem e he), fun e' he' hc' hp => by
    obtain rfl := hD.disj e he e' (Or.inl he') _ (hc.mem e he) hp
    exact absurd (h0 he') hc'⟩

/-- **Gluing in two steps, with free ends.** -/
theorem exists_quot_free [Nonempty S] [CompactSpace S] [T2Space S'] (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hB : B ⊆ 𝔓.A) (K : IsEndGluing r U 𝔇 (𝔓.only B) π U') (hF : Disjoint 𝔓.A F) (hD : 𝔇.IsDiscs U (𝔓.A ∪ F)) (ht : 𝔇.IsTop (𝔓.A ∪ F)) (hc : 𝔇.IsCentre (𝔓.A ∪ F) pt)
    (hπ : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, (𝓝 p).map π = 𝓝 (π p)) :
    ∃ (𝔇' : EndDiscs S' E) (Θ' : S' → T), IsEndGluing r U' 𝔇' (𝔓.without B) Θ' R ∧ 𝔇'.IsDiscs U' ((𝔓.without B).A ∪ F) ∧ 𝔇'.IsTop ((𝔓.without B).A ∪ F) ∧ 𝔇'.IsCentre ((𝔓.without B).A ∪ F) (π ∘ pt) ∧
      (∀ e ∈ (𝔓.without B).A ∪ F, 𝔇'.D e = π '' 𝔇.D e) ∧ (∀ e ∈ (𝔓.without B).A ∪ F, ∀ p ∈ 𝔇.D e, 𝔇'.h e (π p) = 𝔇.h e p) ∧ (∀ p ∈ 𝔓.dom 𝔇 r U, Θ' (π p) = Θ p) ∧
      (∀ p ∈ (𝔓.only B).dom 𝔇 r U, (π p ∈ (𝔓.without B).dom 𝔇' r U' ↔ p ∈ 𝔓.dom 𝔇 r U)) := by
  classical
  obtain ⟨𝔇₀, Θ', h1, h2, h3, h4, h5⟩ := IsEndGluing.exists_quot H hB K
  have hG : ∀ e ∈ (𝔓.without B).A ∪ F, e ∈ 𝔓.A ∪ F ∧ e ∉ B := fun e he => he.elim (fun h => ⟨Or.inl h.1, h.2⟩) fun h => ⟨Or.inr h, fun h' => Set.disjoint_left.1 hF (hB h') h⟩
  have hdom : ∀ e ∈ (𝔓.without B).A ∪ F, 𝔇.D e ⊆ (𝔓.only B).dom 𝔇 r U := fun e he p hp =>
    ⟨hD.sub e (hG e he).1 hp, fun e' he' _ hp' => absurd (hD.disj e (hG e he).1 e' (Or.inl (hB he')) p hp hp' ▸ he') (hG e he).2⟩
  have huniq : ∀ e ∈ (𝔓.without B).A ∪ F, ∀ p ∈ 𝔇.D e, ∀ q ∈ (𝔓.only B).dom 𝔇 r U, π p = π q → p = q := fun e he p hp q hq h => by
    rcases (K.eq_iff p (hdom e he hp) q hq).1 h with h | ⟨e', he', -, ⟨h1, -⟩, -⟩
    · exact h
    · exact absurd (hD.disj e (hG e he).1 e' (Or.inl (hB he')) p hp h1 ▸ he') (hG e he).2
  let hh : E → S' → ℂ := fun e s => if h : ∃ p ∈ 𝔇.D e, π p = s then 𝔇.h e h.choose else 0
  have hhe : ∀ e ∈ (𝔓.without B).A ∪ F, ∀ p ∈ 𝔇.D e, hh e (π p) = 𝔇.h e p := fun e he p hp => by
    have h : ∃ q ∈ 𝔇.D e, π q = π p := ⟨p, hp, rfl⟩
    have h6 : h.choose = p := huniq e he _ h.choose_spec.1 p (hdom e he hp) h.choose_spec.2
    change (if h : ∃ q ∈ 𝔇.D e, π q = π p then 𝔇.h e h.choose else 0) = _
    rw [dif_pos h, h6]
  let 𝔇' : EndDiscs S' E := ⟨fun e => π '' 𝔇.D e, hh⟩
  have H' : IsEndGluing r U' 𝔇' (𝔓.without B) Θ' R := h1.mapEnds (ν := id) (injOn_id _) (image_id _).symm (fun _ _ => rfl) (fun _ _ => rfl) (fun e _ => (h2 e).symm) fun e he s hs => by
    obtain ⟨p, hp, rfl⟩ := (h2 e).subset hs
    exact (hhe e (Or.inl he) p hp).trans (h3 e he p hp).symm
  have hcont : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, ContinuousAt π p := fun p hp => (hπ p hp).le
  have hdo : (𝔓.without B).dom 𝔇' r U' = (𝔓.without B).dom 𝔇₀ r U' := by
    ext s
    refine and_congr_right fun _ => forall₂_congr fun e he => forall_congr' fun _ => ⟨fun h hs => ?_, fun h hs => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := (h2 e).subset hs
      rw [h3 e he p hp, ← hhe e (Or.inl he) p hp]; exact h ⟨p, hp, rfl⟩
    · obtain ⟨p, hp, rfl⟩ := hs
      change _ < r * ‖hh e (π p)‖
      rw [hhe e (Or.inl he) p hp, ← h3 e he p hp]; exact h ((h2 e).superset ⟨p, hp, rfl⟩)
  refine ⟨𝔇', Θ', H', ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨fun e he => ⟨_, hc.mem e (hG e he).1, rfl⟩, fun e he => (hhe e he _ (hc.mem e (hG e he).1)).trans (hc.zero e (hG e he).1)⟩, fun _ _ => rfl, hhe, h4, fun p hp => by rw [hdo]; exact h5 p hp⟩
  · rintro e he _ ⟨p, hp, rfl⟩; exact (K.onto _).2 ⟨p, hdom e he hp, rfl⟩
  · rintro e he _ ⟨p, hp, rfl⟩
    change ‖hh e (π p)‖ < 1
    rw [hhe e he p hp]; exact hD.lt e (hG e he).1 p hp
  · intro e he z hz
    obtain ⟨p, hp, h⟩ := hD.onto e (hG e he).1 z hz
    exact ⟨π p, ⟨p, hp, rfl⟩, (hhe e he p hp).trans h⟩
  · rintro e he _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    exact congrArg π (hD.inj e (hG e he).1 hp hq ((hhe e he p hp).symm.trans (h.trans (hhe e he q hq))))
  · rintro e he e' he' _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain rfl := huniq e' he' q hq p (hdom e he hp) h
    exact hD.disj e (hG e he).1 e' (hG e' he').1 q hp hq
  · intro e he
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← hπ p (hdom e he hp)]
    exact image_mem_map ((ht.isOpen e (hG e he).1).mem_nhds hp)
  · intro e he ρ hρ
    have e1 : {p | p ∈ 𝔇'.D e ∧ ‖𝔇'.h e p‖ ≤ ρ} = π '' {p | p ∈ 𝔇.D e ∧ ‖𝔇.h e p‖ ≤ ρ} := by
      ext s
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, h⟩; exact ⟨p, ⟨hp, by rw [← hhe e he p hp]; exact h⟩, rfl⟩
      · rintro ⟨p, ⟨hp, h⟩, rfl⟩; exact ⟨⟨p, hp, rfl⟩, (congrArg norm (hhe e he p hp)).trans_le h⟩
    rw [e1]
    exact ((ht.isClosed e (hG e he).1 ρ hρ).isCompact.image_of_continuousOn fun p hp => (hcont p (hdom e he hp.1)).continuousWithinAt).isClosed
  · rintro e he _ ⟨p, hp, rfl⟩
    refine ContinuousAt.continuousWithinAt ?_
    have ho := (ht.isOpen e (hG e he).1).mem_nhds hp
    rw [ContinuousAt, ← hπ p (hdom e he hp), tendsto_map'_iff]
    refine Tendsto.congr' (f₁ := 𝔇.h e) ?_ ?_
    · filter_upwards [ho] with q hq using (hhe e he q hq).symm
    · change Tendsto _ _ (𝓝 (hh e (π p)))
      rw [hhe e he p hp]; exact (ht.cont e (hG e he).1).continuousAt ho

/-- The images of the cylinders. -/
def CylFamily.push (𝒵 : CylFamily S E ι) (π : S → S') : CylFamily S' E ι where
  C i := π '' 𝒵.C i
  e₁ := 𝒵.e₁
  e₂ := 𝒵.e₂
  g₁ i t := π (𝒵.g₁ i t)
  g₂ i t := π (𝒵.g₂ i t)
  s := 𝒵.s

section Push

variable {𝒵 : CylFamily S E ι} {up : E → Prop} {ℓ : E → ℤ} {l : List ι} {𝔇' : EndDiscs S' E}
  (K : IsEndGluing r U 𝔇 (𝔓.only B) π U') (hK : CylHypFree U 𝔇 (𝔓.without B) F 𝒵 up ℓ l) (hB : ∀ i ∈ l, ∀ e ∈ B, Disjoint (𝔇.D e) (𝒵.C i))
include K hK hB

theorem CylHypFree.mem_dom {i : ι} (hi : i ∈ l) {p : S} (hp : p ∈ 𝒵.C i) : p ∈ (𝔓.only B).dom 𝔇 r U := ⟨hK.sub i hi hp, fun e he _ h => absurd hp (Set.disjoint_left.1 (hB i hi e he) h)⟩

theorem CylHypFree.eq_of_eq {i : ι} (hi : i ∈ l) {p : S} (hp : p ∈ 𝒵.C i) {q : S} (hq : q ∈ (𝔓.only B).dom 𝔇 r U) (h : π p = π q) : p = q := by
  rcases (K.eq_iff p (hK.mem_dom K hB hi hp) q hq).1 h with h | ⟨e, he, -, ⟨h1, -⟩, -⟩
  · exact h
  · exact absurd hp (Set.disjoint_left.1 (hB i hi e he) h1)

/-- **Cylinders in `S'`.** -/
theorem CylHypFree.push (hd : ∀ e ∈ (𝔓.without B).A ∪ F, 𝔇.D e ⊆ (𝔓.only B).dom 𝔇 r U) (hDe : ∀ e ∈ (𝔓.without B).A ∪ F, 𝔇'.D e = π '' 𝔇.D e) (hh : ∀ e ∈ (𝔓.without B).A ∪ F, ∀ p ∈ 𝔇.D e, 𝔇'.h e (π p) = 𝔇.h e p) :
    CylHypFree U' 𝔇' (𝔓.without B) F (𝒵.push π) up ℓ l where
  level := hK.level
  nodup := hK.nodup
  cyl i hi := by
    have c := hK.cyl i hi
    have a1 := hK.mem₁ i hi
    have a2 := hK.mem₂ i hi
    have in1 : ∀ e ∈ (𝔓.without B).A ∪ F, ∀ p ∈ 𝒵.C i, (π p ∈ 𝔇'.D e ↔ p ∈ 𝔇.D e) := fun e he p hp => by
      rw [hDe e he]
      refine ⟨?_, fun h => ⟨p, h, rfl⟩⟩
      rintro ⟨q, hq, h⟩
      rwa [hK.eq_of_eq K hB hi hp (hd e he hq) h.symm]
    have ij : ∀ p ∈ 𝒵.C i, ∀ q ∈ 𝒵.C i, π p = π q → p = q := fun p hp q hq h => hK.eq_of_eq K hB hi hp (hK.mem_dom K hB hi hq) h
    refine ⟨c.one_le, ?_, ?_, fun t => ⟨_, c.mem₁ t, rfl⟩, fun t => ⟨_, c.mem₂ t, rfl⟩, fun t u h => c.inj₁ (ij _ (c.mem₁ t) _ (c.mem₁ u) h), fun t u h => c.inj₂ (ij _ (c.mem₂ t) _ (c.mem₂ u) h), fun t u => ?_, ?_, ?_, fun t => ?_, fun t => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · change 𝔇'.D (𝒵.e₁ i) ⊆ _; rw [hDe _ a1]; exact image_mono c.sub₁
    · change 𝔇'.D (𝒵.e₂ i) ⊆ _; rw [hDe _ a2]; exact image_mono c.sub₂
    · exact Iff.trans ⟨fun h => ij _ (c.mem₁ t) _ (c.mem₂ u) h, fun h => congrArg π h⟩ (c.eq_iff t u)
    · rintro _ ⟨p, hp, rfl⟩; exact (c.cover₁ p hp).imp (congrArg π) fun ⟨t, h⟩ => ⟨t, congrArg π h⟩
    · rintro _ ⟨p, hp, rfl⟩; exact (c.cover₂ p hp).imp (congrArg π) fun ⟨t, h⟩ => ⟨t, congrArg π h⟩
    · exact (in1 _ a1 _ (c.mem₁ t)).trans (c.disc₁ t)
    · exact (in1 _ a2 _ (c.mem₂ t)).trans (c.disc₂ t)
    · exact (hh _ a1 _ ((c.disc₁ t).2 ht)).trans (c.val₁ t ht)
    · exact (hh _ a2 _ ((c.disc₂ t).2 ht)).trans (c.val₂ t ht)
  mem₁ := hK.mem₁
  mem₂ := hK.mem₂
  not_up₁ := hK.not_up₁
  up₂ := hK.up₂
  le := hK.le
  sub i hi := by rintro _ ⟨p, hp, rfl⟩; exact (K.onto _).2 ⟨p, hK.mem_dom K hB hi hp, rfl⟩
  disj i hi j hj hij := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain rfl := hK.eq_of_eq K hB hj hq (hK.mem_dom K hB hi hp) h
    exact Set.disjoint_left.1 (hK.disj i hi j hj hij) hp hq
  off i hi e he h1 h2 := by
    rw [hDe e he]
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, h⟩
    obtain rfl := hK.eq_of_eq K hB hi hq (hd e he hp) h
    exact Set.disjoint_left.1 (hK.off i hi e he h1 h2) hp hq

end Push

/-- `repAll` is compatible with a map `φ` which respects the discs, on a set `M` which contains the cylinders. -/
theorem repAll_map {S₁ S₂ E ι : Type} {φ : S₁ → S₂} {M : Set S₁} {A₀ : Set E} {𝔇 : EndDiscs S₁ E} {𝔇₂ : EndDiscs S₂ E} (hD : ∀ e ∈ A₀, ∀ p ∈ M, (φ p ∈ 𝔇₂.D e ↔ p ∈ 𝔇.D e)) (hh : ∀ e ∈ A₀, ∀ p ∈ 𝔇.D e, 𝔇₂.h e (φ p) = 𝔇.h e p)
    {𝒵 : CylFamily S₁ E ι} {𝒵₂ : CylFamily S₂ E ι} (h₁ : 𝒵₂.e₁ = 𝒵.e₁) (h₂ : 𝒵₂.e₂ = 𝒵.e₂) (hs : 𝒵₂.s = 𝒵.s) (hg₁ : ∀ i t, 𝒵₂.g₁ i t = φ (𝒵.g₁ i t)) (hg₂ : ∀ i t, 𝒵₂.g₂ i t = φ (𝒵.g₂ i t)) (r : ℝ) (K : List ι) :
    (∀ i ∈ K, 𝒵.e₁ i ∈ A₀ ∧ 𝒵.e₂ i ∈ A₀ ∧ ∀ t, 𝒵.g₁ i t ∈ M ∧ 𝒵.g₂ i t ∈ M) → ∀ {𝔓 : EndPairs E}, (∀ e ∈ A₀, 𝔓.σ e ∈ A₀) → ∀ p ∈ M, repAll 𝔓 𝔇₂ r 𝒵₂ K (φ p) = φ (repAll 𝔓 𝔇 r 𝒵 K p) ∧ repAll 𝔓 𝔇 r 𝒵 K p ∈ M := by
  classical
  induction K with
  | nil => exact fun _ _ _ p hp => ⟨rfl, hp⟩
  | cons i K ih =>
    intro hK 𝔓 hσ p hp
    obtain ⟨m1, m2, m3⟩ := hK i List.mem_cons_self
    obtain ⟨a1, a2⟩ := ih (fun j hj => hK j (List.mem_cons_of_mem _ hj)) (𝔓 := 𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)) (fun e he => by
      change (if e = 𝔓.σ (𝒵.e₁ i) then 𝔓.σ (𝒵.e₂ i) else if e = 𝔓.σ (𝒵.e₂ i) then 𝔓.σ (𝒵.e₁ i) else 𝔓.σ e) ∈ A₀
      split_ifs
      exacts [hσ _ m2, hσ _ m1, hσ _ he]) p hp
    have hdeep : ∀ e, 𝔓.σ e ∈ A₀ → ∀ q ∈ M, (𝔓.IsDeep 𝔇₂ r e (φ q) ↔ 𝔓.IsDeep 𝔇 r e q) := fun e he q hq => by
      unfold EndPairs.IsDeep
      rw [hD _ he q hq]
      exact and_congr_right fun h => by rw [hh _ he q h]
    change dropRep 𝔓 𝔇₂ r (𝒵₂.e₁ i) (𝒵₂.e₂ i) (𝒵₂.g₁ i) (𝒵₂.g₂ i) (𝒵₂.s i) (repAll (𝔓.drop (𝒵₂.e₁ i) (𝒵₂.e₂ i) (𝒵₂.s i)) 𝔇₂ r 𝒵₂ K (φ p)) = φ (dropRep 𝔓 𝔇 r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) (repAll (𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)) 𝔇 r 𝒵 K p)) ∧
      dropRep 𝔓 𝔇 r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) (repAll (𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)) 𝔇 r 𝒵 K p) ∈ M
    rw [h₁, h₂, hs, a1]
    generalize repAll (𝔓.drop (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.s i)) 𝔇 r 𝒵 K p = q at a2 ⊢
    by_cases d1 : 𝔓.IsDeep 𝔇 r (𝒵.e₁ i) q
    · have e1 : dropRep 𝔓 𝔇 r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) q = _ := if_pos d1
      have e2 : dropRep 𝔓 𝔇₂ r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵₂.g₁ i) (𝒵₂.g₂ i) (𝒵.s i) (φ q) = _ := if_pos ((hdeep _ (hσ _ m1) q a2).2 d1)
      rw [e1, e2, hg₂, hh _ (hσ _ m1) q d1.1]; exact ⟨rfl, (m3 _).2⟩
    by_cases d2 : 𝔓.IsDeep 𝔇 r (𝒵.e₂ i) q
    · have e1 : dropRep 𝔓 𝔇 r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) q = _ := (if_neg d1).trans (if_pos d2)
      have e2 : dropRep 𝔓 𝔇₂ r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵₂.g₁ i) (𝒵₂.g₂ i) (𝒵.s i) (φ q) = _ := (if_neg fun h => d1 ((hdeep _ (hσ _ m1) q a2).1 h)).trans (if_pos ((hdeep _ (hσ _ m2) q a2).2 d2))
      rw [e1, e2, hg₁, hh _ (hσ _ m2) q d2.1]; exact ⟨rfl, (m3 _).1⟩
    · have e1 : dropRep 𝔓 𝔇 r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵.g₁ i) (𝒵.g₂ i) (𝒵.s i) q = _ := (if_neg d1).trans (if_neg d2)
      have e2 : dropRep 𝔓 𝔇₂ r (𝒵.e₁ i) (𝒵.e₂ i) (𝒵₂.g₁ i) (𝒵₂.g₂ i) (𝒵.s i) (φ q) = _ := (if_neg fun h => d1 ((hdeep _ (hσ _ m1) q a2).1 h)).trans (if_neg fun h => d2 ((hdeep _ (hσ _ m2) q a2).1 h))
      rw [e1, e2]; exact ⟨rfl, a2⟩

/-- **The pieces of a glued surface.** `Θ` is the gluing of `S` at all pairs, onto `T`, and `π` is the gluing at the pairs in `B`, onto `U'`; the cylinders `C_i` do not meet the discs in `B`. After the removal of the cylinders `Θ'` is the gluing of
`U' ∖ ⋃ π(C_i)` at the pairs `𝔓'` which are joined by chains of cylinders. -/
theorem exists_split_free [TopologicalSpace T] [Nonempty S] [CompactSpace S] [CompactSpace S'] [T2Space S'] [T2Space T] [Finite E] (hr : 0 < r) (hr1 : r ≤ 1) (H : IsEndGluing r U 𝔇 𝔓 Θ R) (hB : B ⊆ 𝔓.A) (K : IsEndGluing r U 𝔇 (𝔓.only B) π U')
    (hF : Disjoint 𝔓.A F) (hD : 𝔇.IsDiscs U (𝔓.A ∪ F)) (ht : 𝔇.IsTop (𝔓.A ∪ F)) (hc : 𝔇.IsCentre (𝔓.A ∪ F) pt) (hπ : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, (𝓝 p).map π = 𝓝 (π p)) (hU : IsClopen U') (hR : IsOpen R)
    {𝒵 : CylFamily S E ι} {up : E → Prop} {ℓ : E → ℤ} {l : List ι} (hK : CylHypFree U 𝔇 (𝔓.without B) F 𝒵 up ℓ l) (hBC : ∀ i ∈ l, ∀ e ∈ B, Disjoint (𝔇.D e) (𝒵.C i)) (hC : ∀ i ∈ l, IsClopen (𝒵.C i)) (hCc : ∀ i ∈ l, IsPreconnected (𝒵.C i))
    (hg₁ : ∀ i ∈ l, Continuous (𝒵.g₁ i)) (hg₂ : ∀ i ∈ l, Continuous (𝒵.g₂ i))
    (P : (S' → T) → S' → Prop) (hcongr : ∀ Θ Θ' : S' → T, ∀ p, Θ' =ᶠ[𝓝 p] Θ → P Θ p → P Θ' p) (hPc : ∀ Θ p, P Θ p → ContinuousAt Θ p)
    (h₁ : ∀ i ∈ l, ∀ Ψ Φ : S' → T, ∀ e ∈ (𝔓.without B).A ∪ F, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Ψ (π (𝒵.g₁ i (a * 𝔇.h e p))) → (∀ᶠ q in 𝓝 p, Φ (π q) = Ψ (π (𝒵.g₁ i (a * 𝔇.h e q)))) → P Φ (π p))
    (h₂ : ∀ i ∈ l, ∀ Ψ Φ : S' → T, ∀ e ∈ (𝔓.without B).A ∪ F, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Ψ (π (𝒵.g₂ i (a * 𝔇.h e p))) → (∀ᶠ q in 𝓝 p, Φ (π q) = Ψ (π (𝒵.g₂ i (a * 𝔇.h e q)))) → P Φ (π p))
    (hP : ∀ p ∈ 𝔓.dom 𝔇 r U, ∀ Ψ : S' → T, (∀ᶠ q in 𝓝 p, Ψ (π q) = Θ q) → P Ψ (π p))
    {J : T → T → Prop} (hJ : Equivalence J) {Pu Tr Nt : Set T} (hTr : ∀ t t', t ∈ Pu → t' ∈ Pu → t ≠ t' → t' ∈ connectedComponent t → t ∈ Tr → J t t')
    (hj₁ : ∀ e ∈ 𝔓.A \ B, 𝔓.c e = 0 → Θ (pt e) ∈ Pu ∧ J (Θ (pt e)) (Θ (pt (𝔓.σ e)))) (hjT : ∀ t ∈ R, Disjoint (connectedComponent t) Nt → t ∈ Tr) (hjN : ∀ t ∈ Nt, ∃ q ∈ 𝔓.dom 𝔇 r U, q ∉ ⋃ i ∈ l, 𝒵.C i ∧ Θ q = t) (hjF : ∀ f ∈ F, Θ (pt f) ∈ Pu) (hU0 : IsOpen (𝔓.dom 𝔇 r U)) :
    ∃ (𝔇' : EndDiscs S' E) (𝔓' : EndPairs E) (Θ' : S' → T) (R' : Set T), IsEndGluing r (U' \ ⋃ i ∈ l, π '' 𝒵.C i) 𝔇' 𝔓' Θ' R' ∧ 𝔇'.IsDiscs U' ((𝔓.without B).A ∪ F) ∧
      (∀ e ∈ (𝔓.without B).A ∪ F, 𝔇'.D e = π '' 𝔇.D e) ∧ (∀ e ∈ (𝔓.without B).A ∪ F, ∀ p ∈ 𝔇.D e, 𝔇'.h e (π p) = 𝔇.h e p) ∧
      (∀ e ∈ 𝔓'.A, e ∈ (𝔓.without B).A ∪ F ∧ ∀ i ∈ l, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i) ∧
      (∀ m : ℝ, 0 ≤ m → m ≤ 1 → (∀ e, ‖𝔓.c e‖ ≤ m) → ∀ e, ‖𝔓'.c e‖ ≤ m) ∧ R' ⊆ R ∧ (∀ t ∈ R, t ∉ R' → t ∈ Tr) ∧
      (∀ p ∈ 𝔓.dom 𝔇 r U, p ∉ ⋃ i ∈ l, 𝒵.C i → π p ∈ 𝔓'.dom 𝔇' r (U' \ ⋃ i ∈ l, π '' 𝒵.C i) ∧ Θ' (π p) = Θ p) ∧ (∀ s ∈ 𝔓'.dom 𝔇' r (U' \ ⋃ i ∈ l, π '' 𝒵.C i), P Θ' s) ∧
      (∀ e ∈ 𝔓'.A, 𝔓'.c e = 0 → Θ' (π (pt e)) ∈ Pu ∧ J (Θ' (π (pt e))) (Θ' (π (pt (𝔓'.σ e))))) ∧
      (∀ e ∈ (𝔓.without B).A ∪ F, (∀ i ∈ l, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i) → e ∉ 𝔓'.A → Θ' (π (pt e)) ∈ Pu ∧ ∃ f ∈ F, J (Θ' (π (pt e))) (Θ (pt f))) ∧
      (∀ f ∈ F, (∃ e ∈ (𝔓.without B).A ∪ F, (∀ i ∈ l, e ≠ 𝒵.e₁ i ∧ e ≠ 𝒵.e₂ i) ∧ e ∉ 𝔓'.A ∧ J (Θ' (π (pt e))) (Θ (pt f))) ∨ ∃ f' ∈ F, f' ≠ f ∧ J (Θ (pt f)) (Θ (pt f'))) ∧
      𝔓'.A = (𝔓.without B).paired 𝒵 F l ∧ ∀ p ∈ (𝔓.only B).dom 𝔇 r U, π p ∈ 𝔓'.dom 𝔇' r (U' \ ⋃ i ∈ l, π '' 𝒵.C i) →
        ∃ p' ∈ 𝔓.dom 𝔇 r U, repAll ((𝔓.without B).plus F) 𝔇.plus r 𝒵.plus l (Sum.inl p) = Sum.inl p' ∧ Θ' (π p) = Θ p' := by
  obtain ⟨𝔇', Θ₁, G1, G2, G3, G4, G5, G6, G7, G8⟩ := exists_quot_free H hB K hF hD ht hc hπ
  have hG : ∀ e ∈ (𝔓.without B).A ∪ F, e ∈ 𝔓.A ∪ F ∧ e ∉ B := fun e he => he.elim (fun h => ⟨Or.inl h.1, h.2⟩) fun h => ⟨Or.inr h, fun h' => Set.disjoint_left.1 hF (hB h') h⟩
  have hdom : ∀ e ∈ (𝔓.without B).A ∪ F, 𝔇.D e ⊆ (𝔓.only B).dom 𝔇 r U := fun e he p hp =>
    ⟨hD.sub e (hG e he).1 hp, fun e' he' _ hp' => absurd (hD.disj e (hG e he).1 e' (Or.inl (hB he')) p hp hp' ▸ he') (hG e he).2⟩
  have hdB : 𝔓.dom 𝔇 r U ⊆ (𝔓.only B).dom 𝔇 r U := fun p hp => ⟨hp.1, fun e he => hp.2 e (hB he)⟩
  have hK' := hK.push K hBC hdom G5 G6
  have hπc : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, ContinuousAt π p := fun p hp => (hπ p hp).le
  have hCi : ∀ i ∈ l, ∀ p ∈ 𝒵.C i, p ∈ (𝔓.only B).dom 𝔇 r U := fun i hi p hp => hK.mem_dom K hBC hi hp
  have hnot : ∀ p ∈ (𝔓.only B).dom 𝔇 r U, p ∉ ⋃ i ∈ l, 𝒵.C i → π p ∉ ⋃ i ∈ l, (𝒵.push π).C i := fun p hp h1 h2 => by
    obtain ⟨i, hi, q, hq, h3⟩ := mem_iUnion₂.1 h2
    exact h1 (mem_iUnion₂.2 ⟨i, hi, hK.eq_of_eq K hBC hi hq hp h3 ▸ hq⟩)
  have hpt0 : ∀ e ∈ (𝔓.without B).A, 𝔓.c e = 0 → Θ₁ (π (pt e)) = Θ (pt e) := fun e he h0 => G7 _ (EndPairs.pt_mem_dom hD hc (Or.inl he.1) fun _ => h0)
  have hptF : ∀ f ∈ F, Θ₁ (π (pt f)) = Θ (pt f) := fun f hf => G7 _ (EndPairs.pt_mem_dom hD hc (Or.inr hf) fun h => (Set.disjoint_left.1 hF h hf).elim)
  have hFw : Disjoint (𝔓.without B).A F := hF.mono_left sdiff_subset
  have hgpre : ∀ (g : ℂ → S), Continuous g → (∀ t, g t ∈ (𝔓.only B).dom 𝔇 r U) → Continuous fun t => π (g t) := fun g hg hgd => continuous_iff_continuousAt.2 fun t => ContinuousAt.comp (g := π) (hπc _ (hgd t)) hg.continuousAt
  have hcomp : ∀ (g : ℂ → S) (_ : Continuous g) (_ : ∀ t, g t ∈ (𝔓.only B).dom 𝔇 r U)
      (_ : ∀ Ψ Φ : S' → T, ∀ e ∈ (𝔓.without B).A ∪ F, ∀ a : ℂ, ∀ p ∈ 𝔇.D e, ‖𝔇.h e p‖ < r → P Ψ (π (g (a * 𝔇.h e p))) → (∀ᶠ q in 𝓝 p, Φ (π q) = Ψ (π (g (a * 𝔇.h e q)))) → P Φ (π p)),
      ∀ Ψ : S' → T, ∀ e ∈ (𝔓.without B).A ∪ F, ∀ a : ℂ, ∀ s ∈ 𝔇'.D e, ‖𝔇'.h e s‖ < r → P Ψ (π (g (a * 𝔇'.h e s))) → P (fun s => Ψ (π (g (a * 𝔇'.h e s)))) s := by
    intro g _ _ hk Ψ e he a s hs h3 h4
    rw [G5 e he] at hs
    obtain ⟨p, hp, rfl⟩ := hs
    rw [G6 e he p hp] at h3 h4
    refine hk Ψ _ e he a p hp h3 h4 ?_
    filter_upwards [(ht.isOpen e (hG e he).1).mem_nhds hp] with q hq
    rw [G6 e he q hq]
  have hj' : JoinHyp 𝔇' (𝔓.without B) r U' Θ₁ R (𝒵.push π) l (π ∘ pt) J Pu Tr Nt := by
    refine ⟨fun e he h0 => ?_, fun e he h0 => ?_, fun t hN => ?_, hjT⟩
    · have := (hj₁ e he h0).1; rw [← hpt0 e he h0] at this; exact this
    · have := (hj₁ e he h0).2
      have h6 : Θ₁ (π (pt (𝔓.σ e))) = Θ (pt (𝔓.σ e)) := hpt0 _ (G1.pairs.mem e he) ((G1.pairs.c_σ e he).trans h0)
      rw [← hpt0 e he h0, ← h6] at this; exact this
    · obtain ⟨q, hq, h3, h4⟩ := hjN t hN
      exact ⟨π q, (G8 q (hdB hq)).2 hq, hnot q (hdB hq) h3, (G7 q hq).trans h4⟩
  obtain ⟨𝔓', Θ', R', Z1, Z2, Z3, Z4, Z5, Z6, Z7, Z8, Z9, Z10, Z11, Z12⟩ := exists_dropAll_free hr hr1 P hcongr hPc hJ hTr G1 hFw G2 hK' hU hR
    (fun i hi => ⟨((hC i hi).isClosed.isCompact.image_of_continuousOn fun p hp => (hπc p (hCi i hi p hp)).continuousWithinAt).isClosed, by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [← hπ p (hCi i hi p hp)]; exact image_mem_map ((hC i hi).isOpen.mem_nhds hp)⟩)
    (fun i hi => (hCc i hi).image π fun p hp => (hπc p (hCi i hi p hp)).continuousWithinAt) G3 G4 hj' (fun f hf => (congrArg (· ∈ Pu) (hptF f hf)).mpr (hjF f hf))
    (fun i hi => hgpre _ (hg₁ i hi) fun t => hCi i hi _ ((hK.cyl i hi).mem₁ t)) (fun i hi => hgpre _ (hg₂ i hi) fun t => hCi i hi _ ((hK.cyl i hi).mem₂ t))
    (fun i hi => hcomp _ (hg₁ i hi) (fun t => hCi i hi _ ((hK.cyl i hi).mem₁ t)) (h₁ i hi)) (fun i hi => hcomp _ (hg₂ i hi) (fun t => hCi i hi _ ((hK.cyl i hi).mem₂ t)) (h₂ i hi))
    (fun s hs => by
      obtain ⟨p, hp, rfl⟩ := (K.onto s).1 hs.1
      have hp' := (G8 p hp).1 hs
      refine hP p hp' _ ?_
      filter_upwards [hU0.mem_nhds hp'] with q hq using G7 q hq)
  refine ⟨𝔇', 𝔓', Θ', R', Z1, G2, G5, G6, Z2, Z3, Z4, Z5, fun p hp h3 => ?_, Z7, Z8, fun e he h3 h4 => ?_, fun f hf => ?_, Z11.trans (EndPairs.paired_congr (𝒵 := 𝒵.push π) (𝒵' := 𝒵) (𝔓 := 𝔓.without B) (𝔓' := 𝔓.without B) rfl rfl rfl rfl F l), fun p hp h3 => ?_⟩
  · have h4 := Z6 (π p) ((G8 p (hdB hp)).2 hp) (hnot p (hdB hp) h3)
    exact ⟨h4.1, h4.2.trans (G7 p hp)⟩
  · obtain ⟨h5, f, hf, h6⟩ := Z9 e he h3 h4
    exact ⟨h5, f, hf, by have h6 : J (Θ' (π (pt e))) (Θ₁ (π (pt f))) := h6; rwa [hptF f hf] at h6⟩
  · rcases Z10 f hf with ⟨e, he, h3, h4, h5⟩ | ⟨f', hf', h3, h4⟩
    · exact Or.inl ⟨e, he, h3, h4, by have h5 : J (Θ' (π (pt e))) (Θ₁ (π (pt f))) := h5; rwa [hptF f hf] at h5⟩
    · exact Or.inr ⟨f', hf', h3, by have h4 : J (Θ₁ (π (pt f))) (Θ₁ (π (pt f'))) := h4; rwa [hptF f hf, hptF f' hf'] at h4⟩
  · obtain ⟨s', h4, h5, h6⟩ := Z12 (π p) h3
    have huniq : ∀ e ∈ (𝔓.without B).A ∪ F, ∀ q ∈ (𝔓.only B).dom 𝔇 r U, π q ∈ 𝔇'.D e → q ∈ 𝔇.D e := fun e he q hq h => by
      rw [G5 e he] at h
      obtain ⟨q', hq', h7⟩ := h
      rcases (K.eq_iff q' (hdom e he hq') q hq).1 h7 with h8 | ⟨e', he', -, ⟨h8, -⟩, -⟩
      · exact h8 ▸ hq'
      · exact absurd (hD.disj e (hG e he).1 e' (Or.inl (hB he')) q' hq' h8 ▸ he') (hG e he).2
    have hP := (isEndGluing_plus G1 hr hFw G2).pairs
    obtain ⟨h7, h8⟩ := repAll_map (φ := (Sum.map π id : PlusDisc S E → PlusDisc S' E)) (M := {x | ∀ q, x = Sum.inl q → q ∈ (𝔓.only B).dom 𝔇 r U}) (A₀ := ((𝔓.without B).plus F).A) (𝔇 := 𝔇.plus) (𝔇₂ := 𝔇'.plus) (by
        rintro (e | f) he (q | x) hq
        · refine inl_mem_plusD.trans (Iff.trans ⟨huniq e (EndPairs.mem_plus_inl.1 he) q (hq q rfl), fun h => ?_⟩ inl_mem_plusD.symm)
          rw [G5 e (EndPairs.mem_plus_inl.1 he)]; exact mem_image_of_mem _ h
        · exact iff_of_false inr_notMem_plusD inr_notMem_plusD
        · exact iff_of_false inl_notMem_plusD inl_notMem_plusD
        · exact inr_mem_plusD.trans inr_mem_plusD.symm) (by
        rintro (e | f) he (q | x) hq
        · exact G6 e (EndPairs.mem_plus_inl.1 he) q (inl_mem_plusD.1 hq)
        · exact absurd hq inr_notMem_plusD
        · exact absurd hq inl_notMem_plusD
        · rfl) (𝒵 := 𝒵.plus) (𝒵₂ := (𝒵.push π).plus) rfl rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) r l
      (fun i hi => ⟨EndPairs.mem_plus_inl.2 (hK.mem₁ i hi), EndPairs.mem_plus_inl.2 (hK.mem₂ i hi), fun t => ⟨fun q h => Sum.inl_injective h ▸ hCi i hi _ ((hK.cyl i hi).mem₁ t), fun q h => Sum.inl_injective h ▸ hCi i hi _ ((hK.cyl i hi).mem₂ t)⟩⟩)
      (𝔓 := (𝔓.without B).plus F) hP.mem (Sum.inl p) (fun q h => Sum.inl_injective h ▸ hp)
    have h9 : Sum.map π id (repAll ((𝔓.without B).plus F) 𝔇.plus r 𝒵.plus l (Sum.inl p)) = Sum.inl s' := h7.symm.trans h5
    rcases h10 : repAll ((𝔓.without B).plus F) 𝔇.plus r 𝒵.plus l (Sum.inl p) with p' | x
    · rw [h10] at h9
      obtain rfl : π p' = s' := Sum.inl_injective h9
      have h11 := (G8 p' (h8 p' h10)).1 h4
      exact ⟨p', h11, rfl, h6.trans (G7 p' h11)⟩
    · rw [h10] at h9
      exact absurd h9 Sum.inr_ne_inl

end SFT
