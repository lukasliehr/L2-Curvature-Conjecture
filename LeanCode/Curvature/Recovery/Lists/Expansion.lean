import Curvature.Connection.Curl.SignedCurl
import Curvature.Recovery.Lists.Frame
import Curvature.Recovery.Lists.WaveProducts
import Curvature.Recovery.Lists.WaveRemainder

/-!
# Signed expansion of the curl source

Proposition `st:massless-baseline:signed-curl:expansion`. The differentiated curl identity is a sum
over `j,l` with the alternating symbol. Each summand has the wave terms `N⁽¹⁾ + P⁽¹⁾`, the
derivative `e_j 𝒯_l` and the frame commutator `[□,e_j] A_l`. The fluxes of the last two are
collected in the exterior derivative. The lists have at most `9 (755 + 3)`, `9 (294 + 788)` and
`9 (23 + 18)` terms with coefficients of modulus at most four, far below `10²⁵`.
-/

open Matrix Set
open scoped ContDiff Manifold Topology Pointwise
noncomputable section

namespace Curvature.Recovery

open Connection (Family FrameAlgebra Mat Setting matD matD_apply matrix D evm sign)
open Connection.Family CurlClasses

section Algebra

variable {B : Type*} [CommRing B] [Algebra ℝ B] (E : FrameAlgebra B)

/-- The second-order part of the commutator on matrices. -/
theorem second_order_split (j : Fin 3) (U : Matrix (Fin 4) (Fin 4) B) :
    ∑ i, ∑ m, (sign i • E.A i) m j.succ • matD (E.D i) (matD (E.D m) U) =
      ∑ m, ∑ p, E.r m p j • matD (E.d m) (matD (E.d p) U) -
        ∑ m, E.k m j • matD (E.d m) (matD E.T U) -
        ∑ m, E.q m j • matD E.T (matD (E.d m) U) - E.a j • matD E.T (matD E.T U) := by
  ext α β
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,matD_apply,smul_eq_mul]
  refine Eq.trans ?_ (E.second_part j (U α β))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ => smul_mul_assoc _ _ _

/-- The summand of the differentiated curl identity, regrouped. The last two terms of that
identity are the frame commutator. -/
theorem curlSummand_split (j l : Fin 3) : E.curlSummand j l =
    (1/2:ℝ) • waveRest E j l + wavePrincipal E j l + matD (E.d j) (E.waveRemainder l) +
      frameCommutator E j l := by
  have hQ : ∑ m, (E.Q - E.square) m j.succ • matD (E.D m) (E.A l.succ) =
      ∑ m, (E.P - E.square) m j.succ • matD (E.D m) (E.A l.succ) -
        ∑ m, E.T (E.A 0 m j.succ) • matD (E.D m) (E.A l.succ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sub_smul]
    refine congrArg (· • _) ?_
    simp only [FrameAlgebra.Q,Matrix.sub_apply,Matrix.add_apply,Matrix.neg_apply,matD_apply]
    ring
  rw [FrameAlgebra.curlSummand,second_order_split,hQ,waveRest,wavePrincipal,frameCommutator]
  simp only [bracketCoeff,smul_add,smul_sub,neg_smul]
  abel

private theorem epsilon_le (i j l : Fin 3) : |WeylArray.epsilon i j l| ≤ 1 := by
  unfold WeylArray.epsilon
  split_ifs <;> simp

/-- Contraction with the alternating symbol multiplies the length by nine. -/
theorem epsilon_list {S : Set B} {N : ℕ} {b : ℝ} (hb : 0 ≤ b)
    {X : Fin 3 → Fin 3 → Matrix (Fin 4) (Fin 4) B} (h : ∀ j l α β, Listed S N b (X j l α β))
    (i : Fin 3) (α β : Fin 4) :
    Listed S (9 * N) b ((∑ j, ∑ l, WeylArray.epsilon i j l • X j l) α β) := by
  simp only [Matrix.sum_apply,Matrix.smul_apply]
  refine (Listed.sum_fin fun j => Listed.sum_fin fun l => (h j l α β).smul _
    (mul_le_of_le_one_left hb (epsilon_le i j l))).mono subset_rfl (le_of_eq ?_) le_rfl
  ring

variable {E}

/-- The expansion of the curl source in a frame algebra with a selection for `F_0l`. -/
theorem curl_expansion (hv : E.Vacuum) (hc : E.Coulomb) (he : ElectricSelection E) (i : Fin 3) :
    ∃ (G : Fin 3 → Matrix (Fin 4) (Fin 4) B) (N P : Matrix (Fin 4) (Fin 4) B),
      (∀ s α β, Listed (E.family divergence) 6822 2 (G s α β)) ∧
      (∀ α β, Listed (E.family source) 9738 4 (N α β)) ∧
      (∀ α β, Listed (nullSet E) 369 2 (P α β)) ∧
      E.boxM (E.signedCurl i) = ∑ s, matD (E.d s) (G s) + N + P := by
  choose N₅ P₅ hN hP h using fun j l => frame_expansion hv hc he j l
  have hT (s j l : Fin 3) (α β : Fin 4) : Listed (E.family divergence) 755 2
      ((if s = j then E.waveRemainder l else 0) α β) := by
    split
    · exact waveRemainder_list hc hv.momentum l α β
    · exact Listed.zero
  refine ⟨fun s => ∑ j, ∑ l, WeylArray.epsilon i j l •
      ((if s = j then E.waveRemainder l else 0) + frameFlux E s j l),
    ∑ j, ∑ l, WeylArray.epsilon i j l • ((1/2:ℝ) • waveRest E j l + N₅ j l),
    ∑ j, ∑ l, WeylArray.epsilon i j l • (wavePrincipal E j l + P₅ j l),fun s => ?_,?_,?_,?_⟩
  · exact epsilon_list (N := 755 + 3) zero_le_two
      (fun j l α β => (hT s j l α β).add (frameFlux_list E s j l α β)) i
  · exact epsilon_list (N := 294 + 788) (by norm_num) (fun j l α β =>
      ((waveRest_unitMat j l hc hv.momentum).scale (by norm_num [abs_of_pos]) α β).add
        (hN j l α β)) i
  · exact epsilon_list (N := 23 + 18) zero_le_two
      (fun j l α β => (wavePrincipal_list E j l α β).add (hP j l α β)) i
  · have hd (j l : Fin 3) : ∑ s, matD (E.d s) (if s = j then E.waveRemainder l else 0) =
        matD (E.d j) (E.waveRemainder l) := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun s _ hs => by
        rw [if_neg hs,map_zero],if_pos rfl]
    have hG : ∑ s, matD (E.d s) (∑ j, ∑ l, WeylArray.epsilon i j l •
        ((if s = j then E.waveRemainder l else 0) + frameFlux E s j l)) =
        ∑ j, ∑ l, WeylArray.epsilon i j l • (matD (E.d j) (E.waveRemainder l) +
          ∑ s, matD (E.d s) (frameFlux E s j l)) := by
      simp only [map_sum,map_smul,map_add]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.smul_sum,Finset.sum_add_distrib,hd]
    rw [hG,hv.box_signedCurl,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← smul_add,← smul_add,curlSummand_split,h]
    congr 1
    abel

end Algebra

section Setting

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
    {t : M → ℝ} (C : Setting I g t)

/-- The wave operator of the smooth algebra on matrices is the entrywise scalar wave operator. -/
theorem evm_boxM (U : Matrix (Fin 4) (Fin 4) (Connection.smoothAlgebra I M)) (p : M) :
    evm I p (C.algebra.boxM U) = matrix C.box (fun q => evm I q U) p := by
  ext α β
  exact C.ev_box p (U α β)

/-- The expansion with the lengths and bounds of the construction. -/
theorem signed_curl_lists (hv : C.metric.Vacuum) (hc : C.Coulomb) (i : Fin 3) :
    ∃ (G : Fin 3 → M → Mat) (G₀ P : M → Mat),
      (∀ j α β, SmoothScalar I fun p => G j p α β) ∧ (∀ α β, SmoothScalar I fun p => G₀ p α β) ∧
      (∀ α β, SmoothScalar I fun p => P p α β) ∧
      (∀ j, MatrixLists (C.family divergence) 6822 2 (G j)) ∧
      MatrixLists (C.family source) 9738 4 G₀ ∧ MatrixLists (nullProducts C) 369 2 P ∧
      ∀ p, matrix C.box (C.signedCurl i) p =
        ∑ j : Fin 3, matrix (D I (C.e j.succ)) (G j) p + G₀ p + P p := by
  obtain ⟨G,N,P,hG,hN,hP,h⟩ := curl_expansion (C.algebra_vacuum hv) (C.algebra_coulomb hc)
    (electric_selection C hv) i
  refine ⟨fun j p => evm I p (G j),fun p => evm I p N,fun p => evm I p P,
    fun j => smooth_evm (G j),smooth_evm N,smooth_evm P,
    fun j => matrixLists_of_algebra C (hG j),matrixLists_of_algebra C hN,
    nullMatrix_of_algebra C hP,fun p => ?_⟩
  have h := congrArg (evm I p) h
  rw [evm_boxM,map_add,map_add,map_sum] at h
  simp only [C.evm_signedCurl,C.evm_d] at h
  exact h

/-- **Proposition** `st:massless-baseline:signed-curl:expansion`. In a Ricci flat maximal setting
with a Coulomb frame there are smooth matrices `G_ij`, `G_i` and `Π_i` such that
`□(curl A)_i = ∑ e_j G_ij + G_i + Π_i`. The entries of `G_ij` and `G_i` belong to the divergence
and to the non-divergence table with constant `10²⁵`. The entries of `Π_i` are real linear
combinations of the principal generators `𝒫`. All entries have at most `10²⁵` terms with
coefficients of modulus at most `10²⁵`. The entries `C.a j` in the tables are `e_j (log n)`, that
is `n⁻¹ e_j n`, by `Connection.Setting.acceleration_log`. The bounds `½ ≤ n ≤ 3/2` are not used. -/
theorem signed_curl_expansion (hv : C.metric.Vacuum) (hc : C.Coulomb) :
    ∃ (G : Fin 3 → Fin 3 → M → Mat) (G₀ P : Fin 3 → M → Mat),
      (∀ i j α β, SmoothScalar I fun p => G i j p α β) ∧
      (∀ i α β, SmoothScalar I fun p => G₀ i p α β) ∧
      (∀ i α β, SmoothScalar I fun p => P i p α β) ∧
      (∀ i p, matrix C.box (C.signedCurl i) p =
        ∑ j : Fin 3, matrix (D I (C.e j.succ)) (G i j) p + G₀ i p + P i p) ∧
      (∀ i j α β, Table C divergence (10 ^ 25) fun p => G i j p α β) ∧
      (∀ i α β, Table C source (10 ^ 25) fun p => G₀ i p α β) ∧
      (∀ i α β, (fun p => P i p α β) ∈ Submodule.span ℝ (nullProducts C)) ∧
      (∀ i j, MatrixLists (C.family divergence) (10 ^ 25) (10 ^ 25) (G i j)) ∧
      (∀ i, MatrixLists (C.family source) (10 ^ 25) (10 ^ 25) (G₀ i)) ∧
      ∀ i, MatrixLists (nullProducts C) (10 ^ 25) (10 ^ 25) (P i) := by
  choose G G₀ P sG sG₀ sP hG hG₀ hP h using fun i => signed_curl_lists C hv hc i
  have hf : ⌊(10:ℝ) ^ 25⌋₊ = 10 ^ 25 := by
    rw [show (10:ℝ) ^ 25 = ((10 ^ 25 : ℕ) : ℝ) by norm_num,Nat.floor_natCast]
  have hG' (i j : Fin 3) := (hG i j).mono subset_rfl (N' := 10 ^ 25) (b' := 10 ^ 25)
    (by norm_num) (by norm_num)
  have hG₀' (i : Fin 3) := (hG₀ i).mono subset_rfl (N' := 10 ^ 25) (b' := 10 ^ 25)
    (by norm_num) (by norm_num)
  have hP' (i : Fin 3) := (hP i).mono subset_rfl (N' := 10 ^ 25) (b' := 10 ^ 25)
    (by norm_num) (by norm_num)
  refine ⟨G,G₀,P,sG,sG₀,sP,h,fun i j α β => ?_,fun i α β => ?_,fun i α β => ?_,hG',hG₀',hP'⟩
  · rw [Table,hf]
    exact hG' i j α β
  · rw [Table,hf]
    exact hG₀' i α β
  · obtain ⟨q,c,u,-,-,hu,he⟩ := hP i α β
    rw [he]
    exact Submodule.sum_mem _ fun h _ => Submodule.smul_mem _ _ (Submodule.subset_span (hu h))

end Setting

end Curvature.Recovery
