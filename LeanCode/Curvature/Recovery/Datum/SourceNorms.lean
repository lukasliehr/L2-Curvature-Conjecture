import Curvature.Recovery.Datum.ContractedProducts
import Curvature.Recovery.Datum.HigherProducts
import Curvature.Recovery.ForcingClasses.Classes
import Curvature.Recovery.TimeWord.Identities

/-!
# Norm of the three differentiated sources

Lemma `st:fd178-1:sources`. By the classes lemma every scalar entry of `d^(m-1) □ curl A`, of
`d^(m-1) [□,Δ]B` and of `d d_{J₁} [□,d_i] d_{J₂} B` is a bounded list over the generators (Q) and
(T). All generators have the bound `C η Y_m` in `L²(dV)`, so the triangle inequality for the lists
and for the entries of the arrays gives the assertion.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal NNReal Manifold Topology Curvature.Optical.FixedFace
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.ForcingModel

open Connection (matrix operatorComm)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Generators (contractions productTerms)
open LapseWords (dW)

variable {κ : ForcingConstants} {m : ℕ}

/-! ### The arrays -/

section Arrays

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

/-- The datum has the generator data of `st:fd178-1:generators`. -/
theorem generator_data : GeneratorData x.C x.B.B where
  vacuum := x.P.slab.vacuum
  coulomb := x.P.slab.coulomb
  lapse_range p := ⟨(x.P.lapse_range p).1,(x.P.lapse_range p).2.trans (by norm_num)⟩
  smooth l α β := x.smooth_B' (l,α,β)

/-- `□ curl A` -/
def curlWave : x.M → Fin 3 × Fin 4 × Fin 4 → ℝ := waveField x.C (curl x.C x.A)

/-- `[□,Δ]B` -/
def leafWave (p : x.M) (a : Fin 3 × Fin 4 × Fin 4) : ℝ :=
  operatorComm x.C.box x.C.lap (fun q => x.B' q a) p

/-- `d_{J₁} [□,d_i] d_{J₂} B` for the marked position `k` of the word `J = J₁ i J₂` -/
def markedWave (W : List (Fin 3)) (k : Fin W.length) (p : x.M) (a : Fin 3 × Fin 4 × Fin 4) : ℝ :=
  dW x.C (W.take k) (operatorComm x.C.box (fun f q => x.C.d f q W[k])
    (dW x.C (W.drop (k + 1)) fun q => x.B' q a)) p

theorem curlWave_entry (i : Fin 3) (α β : Fin 4) : (fun p => x.curlWave p (i,α,β)) =
    fun p => matrix x.C.box (x.C.signedCurl i) p α β := by
  have h : (fun q => curl x.C x.A q (i,α,β)) = fun q => x.C.signedCurl i q α β := by
    funext q
    simp only [Connection.Setting.signedCurl,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    rfl
  funext p
  exact congrArg (fun f => x.C.box f p) h

end Arrays

/-! ### Norms of lists and arrays -/

section Norms

variable (x : ForcingModel.{u₁,u₂,u₃} κ m)

/-- The norm of a list, from the norms of its generators -/
theorem bulk_list {S : Set (x.M → ℝ)} (hS : ∀ f ∈ S, SmoothScalar x.I f) {K : ℝ≥0∞}
    (hK : ∀ f ∈ S, x.leaves.bulk (single f) ≤ K) {N : ℕ} {b : ℝ} {F : x.M → ℝ}
    (hF : F ∈ lists S N b) :
    SmoothScalar x.I F ∧ x.leaves.bulk (single F) ≤ N * (ENNReal.ofReal b * K) := by
  obtain ⟨q,c,u,hq,hc,hu,rfl⟩ := hF
  have hs (h : Fin q) : SmoothScalar x.I fun p => c h * u h p := smooth_multiple _ (hS _ (hu h))
  have he : ∑ h, c h • u h = fun p => ∑ h, c h * u h p := by
    funext p
    rw [Finset.sum_apply]
    rfl
  have hn (h : Fin q) : x.leaves.bulk (single fun p => c h * u h p) ≤ ENNReal.ofReal b * K := by
    rw [x.bulk_scalar (scalar_measurable (hs h))]
    refine (eLpNorm_const_smul_le (c := c h) (f := u h)).trans ?_
    rw [← x.bulk_scalar (scalar_measurable (hS _ (hu h))),← ofReal_norm]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hc h)) (hK _ (hu h))
  rw [he]
  refine ⟨.sum _ hs,(x.bulk_sum hs).trans ((Finset.sum_le_card_nsmul _ _ _ fun h _ => hn h).trans
    ?_)⟩
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr hq) _

/-- The norm of an array is at most the sum of the norms of its entries. -/
theorem bulk_entries {ι : Type*} [Fintype ι] {U : x.M → ι → ℝ} {K : ℝ≥0∞}
    (hU : ∀ b, SmoothScalar x.I (fun p => U p b) ∧ x.leaves.bulk (single fun p => U p b) ≤ K) :
    x.leaves.bulk U ≤ Fintype.card ι * K := by
  have hs : SmoothArray x.I U := fun b => (hU b).1
  rw [x.P.slab.bulk_over x.P.long (K := x.K) hs.measurable]
  have h := eLpNorm_sum_le (μ := (x.P.slab.slabVolume x.P.long).restrict
    (x.t ⁻¹' Icc x.K.left x.K.right)) (p := 2) (s := Finset.univ) (f := fun b p => |U p b|)
    (fun b _ => (hU b).1.mdifferentiable.continuous.abs.aestronglyMeasurable) one_le_two
  refine (eLpNorm_mono_real fun p => ?_).trans (h.trans ((Finset.sum_le_card_nsmul _ _ K
    fun b _ => ?_).trans_eq ?_))
  · rw [Finset.sum_apply,Real.norm_of_nonneg (arrayNorm_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
    simpa only [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
      (f := fun b => |U p b|) fun _ _ => abs_nonneg _
  · refine le_trans (le_of_eq ?_)
      ((x.bulk_scalar (scalar_measurable (hU b).1)).symm.trans_le (hU b).2)
    exact eLpNorm_congr_norm_ae (.of_forall fun p => norm_abs_eq_norm _)
  · rw [Finset.card_univ,nsmul_eq_mul]

end Norms

/-- One constant for all generators in (Q) and (T) -/
theorem generator_norms (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, ∀ F ∈ contractions x.C x.B.B m ∪ productTerms x.C x.B.B m,
      x.leaves.bulk (single F) ≤ ENNReal.ofReal c * (x.eta * x.Y) := by
  obtain ⟨c₁,h₁,hQ⟩ := quadratic_contractions.{u₁,u₂,u₃} κ m
  obtain ⟨c₂,-,hT⟩ := quadratic_time_products.{u₁,u₂,u₃} κ m
  obtain ⟨c₃,-,hH⟩ := higher_generators.{u₁,u₂,u₃} κ m
  have hY (x : ForcingModel.{u₁,u₂,u₃} κ m) : x.X' m ≤ x.Y := le_self_add.trans le_self_add
  refine ⟨max c₁ (max c₂ c₃),h₁.trans (le_max_left _ _),fun x F hF => ?_⟩
  rcases hF with hF | hF | hF
  · exact (hQ x F hF).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  · exact (hT x F hF).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((le_max_left _ _).trans (le_max_right _ _))) (mul_le_mul_right (hY x) _))
  · exact (hH x F hF).trans (mul_le_mul' (ENNReal.ofReal_le_ofReal
      ((le_max_right _ _).trans (le_max_right _ _))) (mul_le_mul_right (hY x) _))

/-- **Lemma** `st:fd178-1:sources`. The norms of `d^(m-1) □ curl A` and of `d^(m-1) [□,Δ]B` and the
sum of the norms of `d d_{J₁} [□,d_i] d_{J₂} B` over all words `J = J₁ i J₂` of length `m` and all
marked positions are at most `C η Y_m` in `L²(dV)`. -/
theorem differentiated_sources (κ : ForcingConstants) (m : ℕ) : ∃ c : ℝ, 1 ≤ c ∧
    ∀ x : ForcingModel.{u₁,u₂,u₃} κ m, x.leaves.bulk (jet x.C (m - 1) x.curlWave) +
      x.leaves.bulk (jet x.C (m - 1) x.leafWave) + ∑ J : Fin m → Fin 3,
        ∑ k : Fin (List.ofFn J).length, x.leaves.bulk (grad x.C (x.markedWave (List.ofFn J) k)) ≤
          ENNReal.ofReal c * (ENNReal.ofReal x.η * x.Y) := by
  obtain ⟨c,h₁,hc⟩ := generator_norms.{u₁,u₂,u₃} κ m
  obtain ⟨N,b,hb,hl⟩ := ForcingClasses.forcing_classes m
  let n₁ := Fintype.card ((Fin (m - 1) → Fin 3) × Fin 3 × Fin 4 × Fin 4)
  let n₂ := Fintype.card (Fin 3 × Fin 3 × Fin 4 × Fin 4)
  let n : ℕ := n₁ + n₁ + Fintype.card (Fin m → Fin 3) * (m * n₂)
  have hc₀ : 0 ≤ c := zero_le_one.trans h₁
  refine ⟨1 + n * (N * (b * c)),le_add_of_nonneg_right (by positivity),fun x => ?_⟩
  have hm : m - 1 + 1 = m := Nat.sub_add_cancel x.datum.order
  obtain ⟨hF,hC,hL⟩ := hl x.C x.B.B x.generator_data
  have hS : ∀ f ∈ contractions x.C x.B.B m ∪ productTerms x.C x.B.B m, SmoothScalar x.I f := by
    rintro f (hf | hf)
    exacts [Generators.contractions_smooth x.generator_data.smooth m f hf,
      Generators.productTerms_smooth x.generator_data.smooth m f hf]
  set K : ℝ≥0∞ := N * (ENNReal.ofReal b * (ENNReal.ofReal c * (x.eta * x.Y))) with hK
  have key {F : x.M → ℝ} (h : F ∈ lists (contractions x.C x.B.B m ∪ productTerms x.C x.B.B m) N b) :
      SmoothScalar x.I F ∧ x.leaves.bulk (single F) ≤ K := x.bulk_list hS (hc x) h
  have hw (w : Fin (m - 1) → Fin 3) : (List.ofFn w).length + 1 = m := by
    rw [List.length_ofFn,hm]
  have h₂ : x.leaves.bulk (jet x.C (m - 1) x.curlWave) ≤ n₁ * K :=
    x.bulk_entries fun ⟨w,i,α,β⟩ => key (by
      have h := hC (List.ofFn w) (hw w) i α β
      rw [← x.curlWave_entry i α β] at h
      exact (funext fun p => jet_apply x.C (m - 1) p w (i,α,β)) ▸ h)
  have h₃ : x.leaves.bulk (jet x.C (m - 1) x.leafWave) ≤ n₁ * K :=
    x.bulk_entries fun ⟨w,j,α,β⟩ => key
      ((funext fun p => jet_apply x.C (m - 1) p w (j,α,β)) ▸ hL (List.ofFn w) (hw w) j α β)
  have h₄ (J : Fin m → Fin 3) (k : Fin (List.ofFn J).length) :
      x.leaves.bulk (grad x.C (x.markedWave (List.ofFn J) k)) ≤ n₂ * K :=
    x.bulk_entries fun ⟨l,j,α,β⟩ => key (hF _ l _ _ (by
      have h₅ : (List.ofFn J).length = m := List.length_ofFn
      have := k.isLt
      rw [List.length_take,List.length_drop]
      omega) j α β)
  have h₅ (J : Fin m → Fin 3) : ∑ k : Fin (List.ofFn J).length,
      x.leaves.bulk (grad x.C (x.markedWave (List.ofFn J) k)) ≤ (m * n₂ : ℕ) * K := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ => h₄ J k).trans_eq ?_
    rw [Finset.card_univ,Fintype.card_fin,List.length_ofFn,nsmul_eq_mul,Nat.cast_mul,mul_assoc]
  have h₆ := Finset.sum_le_card_nsmul Finset.univ _ _ fun J (_ : J ∈ Finset.univ) => h₅ J
  calc _ ≤ n₁ * K + n₁ * K + Fintype.card (Fin m → Fin 3) • ((m * n₂ : ℕ) * K) :=
        add_le_add (add_le_add h₂ h₃) h₆
    _ = ENNReal.ofReal (n * (N * (b * c))) * (x.eta * x.Y) := by
        rw [hK,ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_mul hb,ENNReal.ofReal_natCast,ENNReal.ofReal_natCast,nsmul_eq_mul]
        push_cast [n]
        ring
    _ ≤ _ := mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one)) _

end Curvature.Recovery.ForcingModel
