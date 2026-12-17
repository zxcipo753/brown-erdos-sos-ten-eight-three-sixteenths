module

public import BESPi8.SpecGates
public import BESPi8.CatalogueClosure

@[expose] public section

namespace BESPi8
open Finset

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem minkowski_sum_avoids_eight : SpecGate.minkowski_sum_avoids_eight := by
  intro V ι inst G hf I F u v hne hs hd a ha
  exact minkowski_aux hf I F a {u,v} (card_pair_eq_two_iff.mpr hne) hs hd ha

theorem two_phase_partition_exists : SpecGate.two_phase_partition_exists := by
  intro V inst G
  obtain ⟨Q,P,hq,hp⟩ := partition_aux G
  refine ⟨Q,P,hq,hp,P ∩ Q,P \ Q,rfl,rfl,?_,(disjoint_sdiff_inter P Q).symm,hp.2.2,?_⟩
  · rw [union_comm,sdiff_union_inter]
  · intro X hx
    obtain ⟨hx',hn⟩ := mem_sdiff.mp hx
    exact (hp.2.1 X hx').resolve_left hn

theorem global_preservation_r8 : SpecGate.global_preservation_r8 := by
  intro V inst G hu
  exact ⟨fun _ ha _ hb => small_in_parent hu ha hb,fun _ _ hs ht => preserved_aux hu hs ht⟩

theorem phase2_no_third_shared_vertex : SpecGate.phase2_no_third_shared_vertex := by
  intro V inst G hf A ha B hb
  exact intersection_aux hf ha hb

theorem cert_weight_bounds_valid : SpecGate.cert_weight_bounds_valid := bounds_aux

theorem cert_all_pair_multisets_valid : SpecGate.cert_all_pair_multisets_valid := pair_aux

theorem cert_d144_pair_multisets_valid : SpecGate.cert_d144_pair_multisets_valid :=
  ⟨cert_all_pair_multisets_valid,pair_computation.2⟩

theorem cert_all_5683_C1_valid : SpecGate.cert_all_5683_C1_valid := by
  refine ⟨⟨catalogue_size,catalogue_nodup⟩,?_⟩
  intro c hc
  have h := catalogue_sound c hc
  refine ⟨h.1.1,h.1.2.1,h.1.2.2.2.2,?_⟩
  intro p hp ha
  obtain ⟨ht,hr⟩ := h.2.2.2 p hp ha
  exact ⟨ht,(participants_checked.2.2.2 _ hr).1⟩

def participantsByMod : List ℕ := [
  0x208023,
  0x6284c50106120c02080a7,
  0x39847300a41104018402080c8,
  0x6280c51906120c02080a7,
  0x39887304a41104018402080c8,
  0x398a7310830946020c02080c8,
  0x39867308a41148018402080c8,
  0x39446280a20106120c02080c8,
  0x39847300a40102018402080c8,
  0x39887300830946020c02080c8,
  0x6290c51906120c02080a7,
  0x39827300a41104018402080c8,
  0x1840208044,
  0x628cc50104018402080a7,
  0x39867304a41104018402080c8,
  0x6290c50904018402080a7,
  0x3980730ca41906120c02080c8,
  0x39407100c51106120c02080c8,
  0x3982730ca30106120c02080c8,
  0x6288c50106120c02080a7,
  0x39867308a40948018402080c8,
  0x39867300a40104018402080c8,
  0x39847304a40102018402080c8,
  0x398a6284c50106120c02080c8,
  0x30405080e62906120c02080c8,
  0x398a7310a41148018402080c8,
  0xa4194821840208086,
  0x39887308a40102018402080c8,
  0x31447280c50106120c02080c8,
  0x39887300a41148018402080c8,
  0x39447100c50106120c02080c8,
  0x39847300a40104018402080c8,
  0x39827310a30106120c02080c8,
  0x39887304a40104018402080c8,
  0x39867308a40102018402080c8,
  0x31427280c50106120c02080c8,
  0x39867300a41148018402080c8,
  0x30805100e62906120c02080c8,
  0x39827300a40104018402080c8,
  0x6284c50104018402080a7,
  0xa4114801840208086,
  0x39867304a40104018402080c8,
  0x6288c50904018402080a7,
  0x398a6288c50106120c02080c8,
  0x39847300a41148018402080c8,
  0x398a7300a41104018402080c8,
  0x31407288c51106120c02080c8,
  0x39847304a40104018402080c8,
  0x39887300a41104018402080c8,
  0x39867304a41148018402080c8,
  0x398a7300a41906120c02080c8,
  0x398a7300a20904018402080c8,
  0x106120c0208065,
  0x39867308a41948218402080c8,
  0x39847300a40948018402080c8,
  0x39867300a41104018402080c8,
  0x39867308a40104018402080c8,
  0x628cc50904018402080a7,
  0x39427080c50106120c02080c8,
  0x39847304a41148018402080c8,
  0x3988730ca30106120c02080c8,
  0x39887308a41148018402080c8
]

def isSubseq : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then isSubseq as bs else isSubseq (a :: as) bs

theorem mem_of_isSubseq : ∀ {xs ys : List ℕ}, isSubseq xs ys = true → ∀ c ∈ xs, c ∈ ys
  | [], _, _, _, h => nomatch h
  | _ :: _, [], h, _, _ => by simp [isSubseq] at h
  | a :: as, b :: bs, h, c, hc => by
    unfold isSubseq at h
    by_cases hab : (a == b) = true
    · simp only [hab, ite_true] at h
      rcases List.mem_cons.mp hc with rfl | h'
      · rw [beq_iff_eq.mp hab]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_isSubseq h c h')
    · simp only [hab] at h
      exact List.mem_cons_of_mem _ (mem_of_isSubseq h c hc)

theorem participants_in_mod : ∀ c ∈ participants, c ∈ participantsByMod := by decide +kernel

theorem participants_mod_subseq : isSubseq participantsByMod C1 = true := by decide +kernel

theorem participants_in_book : ∀ c ∈ participants, c ∈ C1 :=
  fun c hc => mem_of_isSubseq participants_mod_subseq c (participants_in_mod c hc)

theorem cert_all_294_C2_valid : SpecGate.cert_all_294_C2_valid := by
  refine ⟨c2_card,⟨participants_checked.1,participants_checked.2.1,?_⟩,?_,?_⟩
  · exact fun c hc => ⟨participants_in_book c hc,(participants_checked.2.2.1 c hc).1⟩
  · intro c hc
    have h := c2_sound c hc
    exact ⟨h.1.1,h.1.2.1,h.1.2.2.2.2,h.2⟩
  · intro V inst G hu hf Q hq ho
    exact matched_copy catalogue_sound c2_sound c2_covered hu hf
      (phase2_no_third_shared_vertex V G hf) hq ho

theorem cert_all_C2_valid : SpecGate.cert_all_C2_valid :=
  fun c hc => (cert_all_294_C2_valid.2.2.1 c hc).2.2.1

theorem two_phase_weighting_inequality : SpecGate.two_phase_weighting_inequality := by
  intro w₁ w₂ K D hd hr hw hc₁ hc₂ hp n E hu hf ho
  obtain ⟨Q,P,hq,ht,_⟩ := two_phase_partition_exists _ E
  obtain ⟨Q₀,h₀,copies⟩ := ho
  rw [phase_one_unique h₀ hq] at copies
  have joined := cert_all_294_C2_valid.2.2.2 _ E hu hf Q hq copies
  have closed := (global_preservation_r8 _ E hu).2 Q P hq ht
  refine weighting_aux w₁ w₂ hd hr hw ht closed ?_
    (fun X hx => transport_book hc₁ (copies X hx))
    (fun X hx => transport_book hc₂ (joined X hx)) hp
  intro p hcard a ha
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp hcard
  exact minkowski_sum_avoids_eight (Fin n) (Graph (Fin n)) E hf P id u v hne
    (fun _ hx => part_sub ht.1 hx) ht.1.2.2 a ha

theorem real_row {w : ℕ → ℕ} {F : Graph ℕ} (h : LocalBound w 384 F) :
    LocalBound (fun s => (w s : ℝ)) 384 F := by
  unfold LocalBound at h ⊢
  have h' : ((384 * F.card : ℕ) : ℝ) ≤
      ((∑ p ∈ powersetCard 2 (verts F), w (mask F p) : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  simpa [Nat.cast_sum, Nat.cast_mul] using h'

theorem real_pair : PairBound (fun s => (W1 s : ℝ)) (fun s => (W2 s : ℝ)) 144 := by
  intro ι I s hs hc ha
  have h := cert_d144_pair_multisets_valid.1 ι I s hs hc ha
  have he (t : ℕ) :
      pay (fun x => (W1 x : ℝ)) (fun x => (W2 x : ℝ)) t = ((pay (R := ℕ) W1 W2 t : ℕ) : ℝ) := by
    unfold pay
    split <;> rfl
  simp only [he]
  have h' : ((∑ i ∈ I, pay (R := ℕ) W1 W2 (s i) : ℕ) : ℝ) ≤ ((144 : ℕ) : ℝ) :=
    Nat.cast_le.mpr h
  simpa [Nat.cast_sum] using h'

theorem bes_pi8_upper_bound_from_C1 : SpecGate.bes_pi8_upper_bound_from_C1 := by
  refine two_phase_weighting_inequality (fun s => (W1 s : ℝ)) (fun s => (W2 s : ℝ)) 384 144
    ?_ ?_ ?_ ?_ ?_ ?_
  · norm_num
  · norm_num
  · intro s hs
    obtain ⟨_,hle,hmax⟩ := (cert_weight_bounds_valid.1.2 s hs).1
    exact ⟨Nat.cast_nonneg _,Nat.cast_le.mpr hle,by exact_mod_cast hmax⟩
  · exact fun c hc => real_row (cert_all_5683_C1_valid.2 c hc).2.2.1
  · exact fun c hc => real_row (cert_all_C2_valid c hc)
  · exact real_pair

theorem bes_pi8_catalogue_coverage : SpecGate.bes_pi8_catalogue_coverage :=
  fun _ _ G hu hf => catalogue_coverage_aux G hu hf

theorem bes_pi8_finite_upper_bound : SpecGate.bes_pi8_finite_upper_bound :=
  fun n E hu hf => bes_pi8_upper_bound_from_C1 n E hu hf (bes_pi8_catalogue_coverage (Fin n) E hu hf)

theorem bes_pi8_asymptotic_upper_bound : SpecGate.bes_pi8_asymptotic_upper_bound :=
  have hfin : ∀ (m : ℕ) (F : Graph (Fin m)), Uniform F → IsG8Free F → 1 ≤ m → 16 * F.card < 3 * m ^ 2 :=
    fun m F hu hf hm => (bes_pi8_finite_upper_bound m F hu hf).2 hm
  ⟨asymptotic_upper_bound_of_finite hfin,
   f3_10_8_upper_bound_of_finite hfin,
   f3_10_8_limsup_le_of_finite hfin⟩

theorem bes_pi8_limit_of_lower_bound : SpecGate.bes_pi8_limit_of_lower_bound :=
  f3_10_8_tendsto_of_lower_bound (fun m F hu hf hm => (bes_pi8_finite_upper_bound m F hu hf).2 hm)

theorem one_weight_lp_dual_barrier : SpecGate.one_weight_lp_dual_barrier :=
  one_weight_lp_dual_barrier_aux

-- A nonempty input witnessing the catalogue hypothesis without any closure theorem.
theorem catalogue_example :
    ∃ E : Graph (Fin 3), Uniform E ∧ IsG8Free E ∧ CatalogueHyp C1 E ∧ E.card = 1 := by
  let e : Finset (Fin 3) := univ
  let E : Graph (Fin 3) := {e}
  have hcard : E.card = 1 := card_singleton _
  refine ⟨E,?_,?_,?_,hcard⟩
  · intro a ha
    have he : a = e := mem_singleton.mp ha
    rw [he]
    exact Finset.card_fin 3
  · constructor
    · intro S hs h _
      have hle := card_le_card hs
      omega
    · intro S hs h
      have hle := card_le_card hs
      omega
  · exact bes_pi8_catalogue_coverage (Fin 3) E
      (fun a ha => by rw [mem_singleton.mp ha]; exact Finset.card_fin 3)
      ⟨fun S hs h _ => by have := card_le_card hs; omega,
       fun S hs h => by have := card_le_card hs; omega⟩

end BESPi8
