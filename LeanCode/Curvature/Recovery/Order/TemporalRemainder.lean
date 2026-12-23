import Curvature.Recovery.Order.TimeSource

/-!
# One time derivative of the spatial source

Lemma `st:a25-temporal-remainder:source`. The commutator of the normal derivative with the leaf
Laplacian gives the equation for `w = TE₀` with the source `T(ΔE₀)`. The source `ΔE₀` is the sum of
one fixed linear map for each of its five classes of products. The normal derivative commutes with
these maps, and the time derivative of each class is a fixed linear map of the products in its row
of the table. A linear map on a joined array of products consists of one multilinear map for each
type of term, and all the maps are chosen before the slab and the fields.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery.TimeSource

open Connection (Mat Setting ev operatorComm smoothAlgebra)

/-! ### Linear maps of joined arrays -/

section Linear

variable {κ κ' o : Type*}

/-- A linear map of a joined array is the sum of one linear map for each part. -/
theorem split_linear (Φ : (κ ⊕ κ' → ℝ) →ₗ[ℝ] o → ℝ) :
    ∃ (Φ₁ : (κ → ℝ) →ₗ[ℝ] o → ℝ) (Φ₂ : (κ' → ℝ) →ₗ[ℝ] o → ℝ),
      ∀ u v, Φ (Sum.elim u v) = Φ₁ u + Φ₂ v := by
  let e := (LinearEquiv.sumArrowLequivProdArrow κ κ' ℝ ℝ).symm.toLinearMap
  refine ⟨Φ ∘ₗ e ∘ₗ LinearMap.inl ℝ _ _,Φ ∘ₗ e ∘ₗ LinearMap.inr ℝ _ _,fun u v => ?_⟩
  have h : Sum.elim u v = e (LinearMap.inl ℝ _ _ u) + e (LinearMap.inr ℝ _ _ v) := by
    rw [← map_add]
    funext b
    cases b <;> simp [e]
  rw [h,map_add]
  rfl

end Linear

/-! ### The rows of the table as linear maps -/

namespace Values

set_option synthInstance.maxSize 1024 in
/-- The entries of the third row are finite in number. -/
instance : Fintype ((Fin 3 × Fin 4 × Fin 4) × (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4 ⊕
    (Fin 3 × Fin 4 × Fin 4) × (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4 ⊕
    (Fin 3 × Fin 4 × Fin 4) × (Fin 3 × Fin 3) × Fin 3 × Fin 4 × Fin 4 ⊕
    (Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 3 × Fin 4 × Fin 4 ⊕
    (Fin 3 × Fin 4 × Fin 4) × (Fin 3 × Fin 4 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4 ⊕
    (Fin 3 × Fin 4 × Fin 4) × (Fin 4 × Fin 4 × Fin 4) × (Fin 2 → Fin 3) × Fin 3 × Fin 4 × Fin 4 ⊕
    (Fin 3 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 3 × Fin 4 × Fin 4 ⊕
    (Fin 3 × Fin 4 × Fin 4) × Fin 3 × (Fin 4 × Fin 4 × Fin 4) × Fin 3 × Fin 3 × Fin 4 × Fin 4) :=
  inferInstance

theorem exists_rows :
    ∃ (Θ₁ Θ₂ Θ₃ Θ₄ Θ₅ : _), (∀ v, (fun b => timeOne b v) = (Θ₁ : (_ → ℝ) →ₗ[ℝ] _ → ℝ) (rowOne v)) ∧
      (∀ v, (fun b => timeTwo b v) = (Θ₂ : (_ → ℝ) →ₗ[ℝ] _ → ℝ) (rowTwo v)) ∧
      (∀ v, (fun b => timeThree b v) = (Θ₃ : (_ → ℝ) →ₗ[ℝ] _ → ℝ) (rowThree v)) ∧
      (∀ v, (fun b => timeFour b v) = (Θ₄ : (_ → ℝ) →ₗ[ℝ] _ → ℝ) (rowFour v)) ∧
      ∀ v, (fun b => timeFive b v) = (Θ₅ : (_ → ℝ) →ₗ[ℝ] _ → ℝ) (rowFive v) := by
  obtain ⟨Θ₁,h₁⟩ := exists_linear (U := rowOne) (W := fun v b => timeOne b v) timeOne_mem
  obtain ⟨Θ₂,h₂⟩ := exists_linear (U := rowTwo) (W := fun v b => timeTwo b v) timeTwo_mem
  obtain ⟨Θ₃,h₃⟩ := exists_linear (U := rowThree) (W := fun v b => timeThree b v) timeThree_mem
  obtain ⟨Θ₄,h₄⟩ := exists_linear (U := rowFour) (W := fun v b => timeFour b v) timeFour_mem
  obtain ⟨Θ₅,h₅⟩ := exists_linear (U := rowFive) (W := fun v b => timeFive b v) timeFive_mem
  exact ⟨Θ₁,Θ₂,Θ₃,Θ₄,Θ₅,h₁,h₂,h₃,h₄,h₅⟩

end Values

section Slab

variable {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t)

/-- The normal derivative commutes with a linear map of finite arrays. -/
theorem time_linear {κ o : Type*} [Fintype κ] (Φ : (κ → ℝ) →ₗ[ℝ] o → ℝ) {U : M → κ → ℝ}
    (hU : SmoothArray I U) (p : M) : time C (fun q => Φ (U q)) p = Φ (time C U p) := by
  obtain ⟨c,hc⟩ := linear_entry Φ
  funext b
  let u (i : κ) : smoothAlgebra I M := ⟨fun q => U q i,hU i⟩
  have h₁ : (∑ i, c b i • u i : smoothAlgebra I M).1 = fun q => Φ (U q) b := by
    funext q
    rw [hc]
    have h : ev I q (∑ i, c b i • u i) = ∑ i, c b i * U q i := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul]; rfl
    exact h
  have h₂ : ev I p (C.algebra.T (∑ i, c b i • u i)) = ∑ i, c b i * time C U p i := by
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Derivation.map_smul,map_smul,smul_eq_mul]; rfl
  rw [hc]
  refine .trans ?_ h₂
  change C.T (fun q => Φ (U q) b) p = C.T (∑ i, c b i • u i : smoothAlgebra I M).1 p
  rw [h₁]

/-- The equation for the time derivative of the remainder. -/
theorem laplacian_time (hv : C.metric.Vacuum) {κ : Type*} {U : M → κ → ℝ} (hU : SmoothArray I U)
    (p : M) (b : κ) : lapField C (time C U) p b = time C (lapField C U) p b -
      2 * ∑ i, ∑ j, C.k i j p * jet C 2 U p (![i,j],b) +
      2 * ∑ i, ∑ j, ∑ l, C.k i j p * C.r i p l j * grad C U p (l,b) -
      2 * ∑ i, C.a i p * grad C (time C U) p (i,b) - C.normSqK p * time C U p b -
      2 * ∑ i, ∑ j, C.k i j p * C.a i p * grad C U p (j,b) := by
  have h := C.T_laplacian (C.vacuum_momentum hv) (C.vacuum_lapseEquation hv) (hU b) p
  have hs (i j : Fin 3) : C.k i j p * C.spatialHessian (fun q => U q b) i j p =
      C.k i j p * jet C 2 U p (![i,j],b) -
        ∑ l, C.k i j p * C.r i p l j * grad C U p (l,b) := by
    rw [Connection.Setting.spatialHessian,mul_sub,Finset.mul_sum,jet_second]
    refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun l _ => ?_)
    rw [grad_apply,mul_assoc]
  simp only [hs,Finset.sum_sub_distrib] at h
  change time C (lapField C U) p b - lapField C (time C U) p b = _ at h
  change _ = 2 * (_ - _) + 2 * ∑ i, C.a i p * grad C (time C U) p (i,b) +
    C.normSqK p * time C U p b + 2 * ∑ i, ∑ j, C.k i j p * C.a i p * grad C U p (j,b) at h
  linarith

theorem time_joined {κ κ' : Type*} (U : M → κ → ℝ) (V : M → κ' → ℝ) (p : M) :
    time C (joined U V) p = Sum.elim (time C U p) (time C V p) := by
  funext b
  cases b <;> rfl

end Slab

end Curvature.Recovery.TimeSource

namespace Curvature.Recovery

open TimeSource
open Connection (Mat Setting)

/-- One time derivative of the spatial source. All the maps are chosen before the slab and the
fields. The equation for `w = TE₀` has the source `T(ΔE₀)`. The maps `P i` and `Q` give the
evolution of the curvature, the maps `Φ₁, …, Φ₅` the five classes of `ΔE₀`, and the maps
`Ψ₁, …, Ψ₅` the time derivative of each class in the products of its row of the table. -/
theorem temporal_remainder_source :
    ∃ (P : Fin 3 → ((Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ]
        (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ)
      (Q : (Fin 4 × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ] ((Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ) →ₗ[ℝ]
        (Fin 4 × Fin 4) × Fin 4 × Fin 4 → ℝ)
      (Φ₁ Φ₂ Φ₃ Φ₄ Φ₅ Ψ₁ Ψ₂ Ψ₃ Ψ₄ Ψ₅ : (_ → ℝ) →ₗ[ℝ] Fin 3 × Fin 4 × Fin 4 → ℝ),
      ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
        {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
        (C : Setting I g t) {B : Fin 3 → M → Mat},
        C.metric.Vacuum → C.Coulomb → (∀ l u v, SmoothScalar I fun p => B l p u v) →
        (∀ l u v p, C.lap (fun q => B l q u v) p = -curlA C l p u v) → ∀ p,
        (∀ b, lapField C (time C (curlError C B)) p b =
          time C (lapField C (curlError C B)) p b -
          2 * ∑ i, ∑ j, C.k i j p * jet C 2 (curlError C B) p (![i,j],b) +
          2 * ∑ i, ∑ j, ∑ l, C.k i j p * C.r i p l j * grad C (curlError C B) p (l,b) -
          2 * ∑ i, C.a i p * grad C (time C (curlError C B)) p (i,b) -
          C.normSqK p * time C (curlError C B) p b -
          2 * ∑ i, ∑ j, C.k i j p * C.a i p * grad C (curlError C B) p (j,b)) ∧
        time C (curvatureField C) p = ∑ i, P i (fun b => grad C (curvatureField C) p (i,b)) +
          Q (connectionField C p) (curvatureField C p) ∧
        lapField C (curlError C B) p = Φ₁ (classOne C B p) + Φ₂ (classTwo C B p) +
          Φ₃ (classThree C B p) + Φ₄ (classFour C B p) + Φ₅ (classFive C p) ∧
        time C (fun q => Φ₁ (classOne C B q)) p = Ψ₁ (tableOne C B p) ∧
        time C (fun q => Φ₂ (classTwo C B q)) p = Ψ₂ (tableTwo C B p) ∧
        time C (fun q => Φ₃ (classThree C B q)) p = Ψ₃ (tableThree C B p) ∧
        time C (fun q => Φ₄ (classFour C B q)) p = Ψ₄ (tableFour C B p) ∧
        time C (fun q => Φ₅ (classFive C q)) p = Ψ₅ (tableFive C p) ∧
        time C (lapField C (curlError C B)) p = Ψ₁ (tableOne C B p) + Ψ₂ (tableTwo C B p) +
          Ψ₃ (tableThree C B p) + Ψ₄ (tableFour C B p) + Ψ₅ (tableFive C p) := by
  obtain ⟨Φ,hΦ⟩ := Elliptic.spatial_class.{u₁,u₂,u₃,0,u₃}
  obtain ⟨Φ₁,Φ₁',h₁⟩ := split_linear Φ
  obtain ⟨Φ₂,Φ₂',h₂⟩ := split_linear Φ₁'
  obtain ⟨Φ₃,Φ₃',h₃⟩ := split_linear Φ₂'
  obtain ⟨Φ₄,Φ₅,h₄⟩ := split_linear Φ₃'
  obtain ⟨Θ₁,Θ₂,Θ₃,Θ₄,Θ₅,k₁,k₂,k₃,k₄,k₅⟩ := Values.exists_rows
  refine ⟨principal,quadratic,Φ₁,Φ₂,Φ₃,Φ₄,Φ₅,Φ₁ ∘ₗ Θ₁,Φ₂ ∘ₗ Θ₂,Φ₃ ∘ₗ Θ₃,Φ₄ ∘ₗ Θ₄,Φ₅ ∘ₗ Θ₅,?_⟩
  intro E H M _ _ _ _ _ _ I _ g t C B hv hc hB he p
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hA := smooth_spatial C
  have s₁ : SmoothArray I (classOne C B) := (fields_smooth C).2.2.2.1.tensor hb.grad
  have s₂ : SmoothArray I (classTwo C B) := hA.grad.tensor hb.grad
  have s₃ : SmoothArray I (classThree C B) := hA.tensor (hb.jet 2)
  have s₄ : SmoothArray I (classFour C B) := (hA.tensor hA).tensor hb.grad
  have s₅ : SmoothArray I (classFive C) := hA.tensor hA.grad
  have r₁ : time C (classOne C B) p = Θ₁ (tableOne C B p) :=
    (time_one C hB hv p).trans (k₁ (valuesAt C B p))
  have r₂ : time C (classTwo C B) p = Θ₂ (tableTwo C B p) :=
    (time_two C hB p).trans (k₂ (valuesAt C B p))
  have r₃ : time C (classThree C B) p = Θ₃ (tableThree C B p) :=
    (time_three C hB p).trans (k₃ (valuesAt C B p))
  have r₄ : time C (classFour C B) p = Θ₄ (tableFour C B p) :=
    (time_four C hB p).trans (k₄ (valuesAt C B p))
  have r₅ : time C (classFive C) p = Θ₅ (tableFive C p) :=
    (time_five C (B := B) p).trans (k₅ (valuesAt C B p))
  let U := joined (classOne C B) (joined (classTwo C B) (joined (classThree C B)
    (joined (classFour C B) (classFive C))))
  have hU : SmoothArray I U := s₁.joined (s₂.joined (s₃.joined (s₄.joined s₅)))
  have hs : lapField C (curlError C B) = fun q => Φ (U q) := funext fun q => by
    obtain ⟨K,_,J,_,_,L⟩ := C.levels (t q) (mem_range_self q)
    exact hΦ C L hv hc hB (fun l u v x => he l u v x.1) ⟨q,rfl⟩
  refine ⟨laplacian_time C hv (curlError_smooth C hB) p,curvature_evolution C hv p,?_,
    (time_linear C Φ₁ s₁ p).trans (congrArg Φ₁ r₁),(time_linear C Φ₂ s₂ p).trans (congrArg Φ₂ r₂),
    (time_linear C Φ₃ s₃ p).trans (congrArg Φ₃ r₃),(time_linear C Φ₄ s₄ p).trans (congrArg Φ₄ r₄),
    (time_linear C Φ₅ s₅ p).trans (congrArg Φ₅ r₅),?_⟩
  · rw [hs]
    change Φ (Sum.elim (classOne C B p) (Sum.elim (classTwo C B p) (Sum.elim (classThree C B p)
      (Sum.elim (classFour C B p) (classFive C p))))) = _
    rw [h₁,h₂,h₃,h₄]
    simp only [add_assoc]
  · rw [hs,time_linear C Φ hU p,time_joined,time_joined,time_joined,time_joined,h₁,h₂,h₃,h₄,
      r₁,r₂,r₃,r₄,r₅]
    simp only [LinearMap.comp_apply,add_assoc]

end Curvature.Recovery
