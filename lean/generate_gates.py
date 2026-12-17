"""Native reference propositions. All catalogue and weight literals come from the inputs."""
from generate_catalogue import *
from profile_dfs import json
from textwrap import dedent,indent
import re


defs={}
def let(name,body):
    defs[name]=dedent(body).strip()
let('supportOf','let supportOf {V : Type} [DecidableEq V] (F : Finset (Finset V)) := F.biUnion id')
let('triplesOnly','let triplesOnly {V : Type} (F : Finset (Finset V)) := ∀ e ∈ F, e.card = 3')
let('sparse8','''
let sparse8 {V : Type} [DecidableEq V] (F : Finset (Finset V)) :=
  (∀ S ⊆ F, 2 ≤ S.card → S.card ≤ 7 → S.card + 2 ≤ (supportOf S).card) ∧
  (∀ S ⊆ F, S.card = 8 → 11 ≤ (supportOf S).card)''')
let('tenEightFree','''
let tenEightFree {V : Type} [DecidableEq V] (F : Finset (Finset V)) :=
  ∀ S ⊆ F, S.card = 8 → 11 ≤ (supportOf S).card''')
let('ex10_8','''
let ex10_8 (n : ℕ) : ℕ :=
  (@Finset.filter (Finset (Finset (Fin n))) (fun E => triplesOnly E ∧ tenEightFree E)
    (fun _ => Classical.propDecidable _) univ).sup Finset.card''')
let('witnessFor','''
let witnessFor {V : Type} [DecidableEq V] (F : Finset (Finset V)) (p : Finset V) (j : ℕ) :=
  ∃ S ⊆ F, S.card = j ∧ (p ∪ supportOf S).card ≤ j+2''')
let('truncated','''
let truncated {V : Type} [DecidableEq V] (F : Finset (Finset V)) (p : Finset V) :=
  insert 0 (@Finset.filter ℕ (witnessFor F p) (fun _ => Classical.propDecidable _) (Icc 1 7))''')
let('bitsFor','''
let bitsFor {V : Type} [DecidableEq V] (F : Finset (Finset V)) (p : Finset V) :=
  (List.range 7).foldr (fun i (b : ℕ) =>
    (if decide (i+1 ∈ truncated F p) then 2^i else 0) ||| b) 0''')
let('smallBit','let smallBit (s : ℕ) := s.testBit 0 || s.testBit 1')
let('oriented','''
let oriented (s t : ℕ) :=
  (s == 1 && t == 40) || (s == 5 && t == 40) || (s == 5 && t == 44) ||
  (s == 11 && t == 20) || (s == 1 && t == 20) || (s == 3 && t == 20)''')
let('eitherWay','let eitherWay (s t : ℕ) := oriented s t || oriented t s')
let('firstMerge','''
let firstMerge {V : Type} [DecidableEq V] (F H : Finset (Finset V)) :=
  ∃ p : Finset V, p.card = 2 ∧ smallBit (bitsFor F p) = true ∧ smallBit (bitsFor H p) = true''')
let('lastMerge','''
let lastMerge {V : Type} [DecidableEq V] (F H : Finset (Finset V)) :=
  ∃ p : Finset V, p.card = 2 ∧ eitherWay (bitsFor F p) (bitsFor H p) = true''')
let('generatedBy','''
let generatedBy {V : Type} [DecidableEq V] (F : Finset (Finset V)) :=
  ∀ T : Finset (Finset V) → Prop, (∀ e, T {e}) →
    (∀ A B, T A → T B → Disjoint A B → firstMerge A B → T (A ∪ B)) → T F''')
let('tiles','''
let tiles {V : Type} [DecidableEq V] (G : Finset (Finset V)) (P : Finset (Finset (Finset V))) :=
  P.biUnion id = G ∧ (∀ A ∈ P, A.Nonempty) ∧ ∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B''')
let('separate','''
let separate {V : Type} (r : Finset (Finset V) → Finset (Finset V) → Prop)
    (P : Finset (Finset (Finset V))) := ∀ A ∈ P, ∀ B ∈ P, A ≠ B → ¬ r A B''')
let('initialParts','''
let initialParts {V : Type} [DecidableEq V] (G : Finset (Finset V))
    (Q : Finset (Finset (Finset V))) :=
  tiles G Q ∧ (∀ A ∈ Q, generatedBy A) ∧ separate firstMerge Q''')
let('coupled','''
let coupled {V : Type} [DecidableEq V] (Q : Finset (Finset (Finset V))) (X : Finset (Finset V)) :=
  ∃ A ∈ Q, ∃ B ∈ Q, A ≠ B ∧ lastMerge A B ∧ X = A ∪ B''')
let('lastParts','''
let lastParts {V : Type} [DecidableEq V] (G : Finset (Finset V))
    (Q P : Finset (Finset (Finset V))) :=
  tiles G P ∧ (∀ X ∈ P, X ∈ Q ∨ coupled Q X) ∧ separate lastMerge (P ∩ Q)''')
let('sixSevenNine','let sixSevenNine (m : ℕ) := m = 6 ∨ m = 7 ∨ m = 9')
let('hasEntry','let hasEntry (s j : ℕ) := j == 0 || (decide (j ≤ 7) && s.testBit (j-1))')
let('r8PairCap','''
let r8PairCap (w : ℕ → ℝ) (d : ℝ) :=
  ∀ (ι : Type) (I : Finset ι) (s : ι → ℕ),
    (∀ i ∈ I, s i < 128) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j → !(smallBit (s i) && smallBit (s j)) = true) →
    (∀ a : ι → ℕ, (∀ i ∈ I, hasEntry (s i) (a i) = true) → (∑ i ∈ I, a i) ≠ 8) →
    (∑ i ∈ I, w (s i)) ≤ d''')
let('unboundedMask','''
let unboundedMask (s : ℕ) :=
  !smallBit s && !((List.replicate 8 s).foldr (fun a (f : ℕ → Bool) t =>
    (List.range 8).any fun j => decide (j ≤ t) && hasEntry (a % 128) j && f (t-j))
      (fun t => t == 0) 8)''')
let('pairwiseCap','''
let pairwiseCap {R : Type} [AddCommMonoid R] [LE R] (w v : ℕ → R) (d : R) :=
  ∀ (ι : Type) (I : Finset ι) (s : ι → ℕ),
    (∀ i ∈ I, s i < 256) →
    (∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      (!(smallBit (s i % 128) && smallBit (s j % 128)) &&
        !(decide (s i < 128) && decide (s j < 128) && eitherWay (s i) (s j))) = true) →
    (∀ a : ι → ℕ, (∀ i ∈ I, hasEntry (s i % 128) (a i) = true) → (∑ i ∈ I, a i) ≠ 8) →
    (∑ i ∈ I, if s i < 128 then w (s i) else v (s i % 128)) ≤ d''')
let('enough','''
let enough {R : Type} [Semiring R] [LE R] {V : Type} [DecidableEq V]
    (w : ℕ → R) (k : R) (F : Finset (Finset V)) :=
  k * (F.card : R) ≤ ∑ p ∈ (supportOf F).powersetCard 2, w (bitsFor F p)''')
let('graphAt','''
let graphAt (c : ℕ) : Finset (Finset ℕ) :=
  ((List.range ((c >>> 5) % 32)).map fun i =>
    let t := c >>> (10 + 15*i)
    ({t % 32, (t >>> 5) % 32, (t >>> 10) % 32} : Finset ℕ)).toFinset''')
let('represented','''
let represented {V : Type} [DecidableEq V] (cs : List ℕ) (F : Finset (Finset V)) :=
  ∃ c ∈ cs, ∃ g : V → ℕ, Set.InjOn g (supportOf F) ∧ F.image (Finset.image g) = graphAt c''')
let('isEndpoint','''
let isEndpoint (s : ℕ) :=
  s == 1 || s == 3 || s == 5 || s == 11 || s == 20 || s == 40 || s == 44''')
let('identified','''
let identified (p : Finset ℕ) (F : Finset (Finset ℕ)) :=
  F.image (Finset.image fun x => if x = p.sup id then (∑ y ∈ p, y) - p.sup id else x)''')
cert=json.loads((ROOT/'bes8_cert.json').read_text())
for i in (1,2):
    lit=hex(int.from_bytes(bytes(cert[f'W{i}_num']),'little'))
    let(f'tab{i}',f'let tab{i} (s : ℕ) : ℕ := ({lit} >>> (8*s)) % 256')
small=sorted({code(n,e) for s,(n,e,x,y) in rootlist()})
def native_data():
    # The literals on the right are rederived, never read from the Lean constants.
    C=list(catalogue())
    D=sorted({code(len(z[6])+2,z[6]) for z in gluings()})
    let('firstBook','let firstBook : List ℕ :=\n  '+' ++ (\n  '.join(hexes([code(C[i][0],C[i][1]) for i in ids]) for ids in indices(C))+')'*(SHARDS-1))
    let('secondBook','let secondBook : List ℕ := '+hexes(D))
    let('shortBook','let shortBook : List ℕ := '+hexes(small))
bodies={}
def gate(name,s):
    bodies[name]=dedent(s).strip()
gate('minkowski_sum_avoids_eight','''
∀ (V ι : Type) [DecidableEq V] (G : Finset (Finset V)), sparse8 G →
  ∀ (I : Finset ι) (F : ι → Finset (Finset V)) (u v : V), u ≠ v →
    (∀ i ∈ I, F i ⊆ G) →
    (∀ i ∈ I, ∀ k ∈ I, i ≠ k → Disjoint (F i) (F k)) →
    ∀ a : ι → ℕ, (∀ i ∈ I, a i ∈ truncated (F i) {u,v}) → (∑ i ∈ I, a i) ≠ 8''')
gate('two_phase_partition_exists','''
∀ (V : Type) [DecidableEq V] (G : Finset (Finset V)),
  ∃ Q P, initialParts G Q ∧ lastParts G Q P ∧
    ∃ U M : Finset (Finset (Finset V)), U = P ∩ Q ∧ M = P \\ Q ∧ P = U ∪ M ∧ Disjoint U M ∧
      separate lastMerge U ∧ ∀ X ∈ M, coupled Q X''')
gate('global_preservation_r8','''
∀ (V : Type) [DecidableEq V] (G : Finset (Finset V)), triplesOnly G →
  (∀ A ⊆ G, ∀ B ⊆ G,
    (∀ q : Finset V, q.card = 2 → witnessFor A q 1 → witnessFor B q 1 → False) →
    ∀ p j, j ≤ 2 → witnessFor (A ∪ B) p j → witnessFor A p j ∨ witnessFor B p j) ∧
  ∀ Q P, initialParts G Q → lastParts G Q P → separate firstMerge P''')
gate('phase2_no_third_shared_vertex','''
∀ (V : Type) [DecidableEq V] (G : Finset (Finset V)), sparse8 G →
  ∀ A ⊆ G, ∀ B ⊆ G, Disjoint A B → (supportOf A).card = A.card + 2 →
  (supportOf B).card = B.card + 2 → sixSevenNine (A.card + B.card) →
  ∀ p : Finset V, p.card = 2 → p ⊆ supportOf A → p ⊆ supportOf B →
    supportOf A ∩ supportOf B = p''')
gate('cert_weight_bounds_valid','''
((tab1 0 = 0 ∧ tab2 0 = 0) ∧
  ∀ s < 128, (0 ≤ tab2 s ∧ tab2 s ≤ tab1 s ∧ tab1 s ≤ 144) ∧
    (unboundedMask s = true → tab1 s = 0 ∧ tab2 s = 0)) ∧
  ((List.range 128).filter unboundedMask).length = 12''')
gate('cert_all_pair_multisets_valid','pairwiseCap tab1 tab2 144')
gate('cert_d144_pair_multisets_valid','''
let price (s : ℕ) := if s < 128 then tab1 s else tab2 (s % 128)
let choices := (List.range 256).filter fun s => decide (0 < price s)
let attainable (l : List ℕ) : ℕ → Bool :=
  l.foldr (fun a (f : ℕ → Bool) t => (List.range 8).any fun j =>
    decide (j ≤ t) && hasEntry (a % 128) j && f (t-j)) (fun t => t == 0)
let nextSet (l : List ℕ) := choices.filter fun s =>
  (l.all fun x => decide (x ≤ s) && (!(smallBit (s % 128) && smallBit (x % 128)) &&
    !(decide (s < 128) && decide (x < 128) && eitherWay s x))) && !attainable (s :: l) 8
let step (f : List ℕ → List (List ℕ)) (l : List ℕ) :=
  l :: (nextSet l).flatMap (fun s => f (s :: l))
let states := step (step (step (fun l => [l]))) []
pairwiseCap tab1 tab2 144 ∧ states.length = 176 ∧
  (states.map (fun l => (l.map price).sum)).max? = some 144''')
gate('cert_all_5683_C1_valid','''
(firstBook.length = 5683 ∧ firstBook.Nodup) ∧ ∀ c ∈ firstBook,
  triplesOnly (graphAt c) ∧ sparse8 (graphAt c) ∧ enough tab1 384 (graphAt c) ∧
  ∀ p ∈ (supportOf (graphAt c)).powersetCard 2, isEndpoint (bitsFor (graphAt c) p) = true →
    (supportOf (graphAt c)).card = (graphAt c).card + 2 ∧ c ∈ shortBook''')
gate('cert_all_294_C2_valid','''
(secondBook.length = 294 ∧ secondBook.Nodup) ∧
  (shortBook.length = 62 ∧ shortBook.Nodup ∧
    ∀ c ∈ shortBook, c ∈ firstBook ∧ (supportOf (graphAt c)).card = (graphAt c).card + 2) ∧
  (∀ c ∈ secondBook, triplesOnly (graphAt c) ∧ sparse8 (graphAt c) ∧ enough tab2 384 (graphAt c) ∧
    (supportOf (graphAt c)).card = (graphAt c).card + 2 ∧ sixSevenNine (graphAt c).card ∧
    ∀ p ∈ (supportOf (graphAt c)).powersetCard 2,
      (identified p (graphAt c)).card = (graphAt c).card → ¬ sparse8 (identified p (graphAt c))) ∧
  ∀ (V : Type) [DecidableEq V] (G : Finset (Finset V)), triplesOnly G → sparse8 G →
    ∀ Q, initialParts G Q → (∀ F ∈ Q, represented firstBook F) →
    ∀ X, coupled Q X → represented secondBook X''')
conclusion='''
∀ (n : ℕ) (E : Finset (Finset (Fin n))), triplesOnly E → sparse8 E →
  (∃ Q, initialParts E Q ∧ ∀ F ∈ Q, represented firstBook F) →
  8 * E.card ≤ 3 * n.choose 2 ∧ (1 ≤ n → 16 * E.card < 3 * n ^ 2)'''
gate('cert_all_C2_valid','∀ c ∈ secondBook, enough tab2 384 (graphAt c)')
gate('two_phase_weighting_inequality','''
∀ (w₁ w₂ : ℕ → ℝ) (K D : ℝ), 0 < D → 3 * K = 8 * D →
  (∀ s < 128, 0 ≤ w₂ s ∧ w₂ s ≤ w₁ s ∧ w₁ s ≤ D) →
  (∀ c ∈ firstBook, enough w₁ K (graphAt c)) →
  (∀ c ∈ secondBook, enough w₂ K (graphAt c)) →
  pairwiseCap w₁ w₂ D →'''+indent(conclusion,'  '))
gate('bes_pi8_upper_bound_from_C1',conclusion)
gate('bes_pi8_catalogue_coverage','''
∀ (V : Type) [DecidableEq V] (G : Finset (Finset V)), triplesOnly G → sparse8 G →
  ∃ Q, initialParts G Q ∧ ∀ F ∈ Q, represented firstBook F''')
gate('bes_pi8_finite_upper_bound','''
∀ (n : ℕ) (E : Finset (Finset (Fin n))), triplesOnly E → sparse8 E →
  8 * E.card ≤ 3 * n.choose 2 ∧ (1 ≤ n → 16 * E.card < 3 * n ^ 2)''')
gate('bes_pi8_asymptotic_upper_bound','''
(∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ E : Finset (Finset (Fin n)),
  triplesOnly E → tenEightFree E → (E.card : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 16 + ε) ∧
(∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, (ex10_8 n : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 16 + ε) ∧
Filter.limsup (fun n : ℕ => (ex10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop ≤ 3 / 16''')
gate('bes_pi8_limit_of_lower_bound','''
(∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ n ≥ N₀, 3 / 16 - ε ≤ (ex10_8 n : ℝ) / (n : ℝ) ^ 2) →
  Filter.Tendsto (fun n : ℕ => (ex10_8 n : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds (3 / 16))''')
gate('one_weight_lp_dual_barrier','''
∀ (w : ℕ → ℝ) (t : ℝ),
  (∀ s < 128, 0 ≤ w s) →
  (∀ c ∈ firstBook, enough w t (graphAt c)) →
  r8PairCap w 1 →
  5053 * t ≤ 13272''')
EXTRAS=[
  'catalogue_example','phase_one_unique','pair_computation','catalogue_sound',
  'c2_sound','c2_covered','participants_checked','computed_eq','free_sound','tree_sound',
  'c1_internal_closed','c1_orb_closed','c1_ext_all_compat','orbTreeOf_valid','two_graph_density_bound'
]
def native():
    native_data()
    out=header('Main').replace('namespace BESPi8','open Finset\nnamespace BESPi8.Audit')
    for name,body in bodies.items():
        for key,s in reversed(list(defs.items())):
            if re.search(r'\b'+key+r'\b',body):
                body=s+'\n'+body
        out+=f'theorem spec_gate_{name} :\n    SpecGate.{name} =\n    (\n'+indent(body,'      ')+') := rfl\n\n'
    out+='theorem verified_bundle :\n    '+' ∧\n    '.join('SpecGate.'+n for n in bodies)+' :=\n  ⟨'
    out+=',\n    '.join('BESPi8.'+n for n in bodies)+'⟩\n\nend BESPi8.Audit\n\n'
    names=[*bodies,*['Audit.spec_gate_'+n for n in bodies],'Audit.verified_bundle',*EXTRAS]
    out+=''.join('#print axioms BESPi8.'+n+'\n' for n in names)
    return out
if __name__=='__main__':
    (DST/'Audit.lean').write_text(native())
