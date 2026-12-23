import Curvature.Cartan.Remainder.SourceForm

/-!
# The rows of the source table in divergence form

Step 2 of `st:a20-cartan-remainder:window`. Every row of the table of
`st:a25-temporal-remainder:source` and the commutator of `T` with the Laplacian split at the sizes
`XU` and `U² + XYU + X²Y² + |A||dA₀|Y`. Consequently `ΔTE₀ = div F + G` with these bounds.
-/

open Filter Module Set
open scoped ContDiff Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Cartan.Remainder

open Connection (Mat Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)
open Recovery
open Recovery.TimeSource (tableOne tableTwo tableThree tableFour tableFive)

section Rows

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}

/-- The indices of `A` and of `𝐑`. -/
abbrev IndexA := Fin 3 × Fin 4 × Fin 4
abbrev IndexR := (Fin 4 × Fin 4) × Fin 4 × Fin 4

variable (C : Setting I g t) {B : Fin 3 → M → Mat} (hB : ∀ l u v, SmoothScalar I fun p => B l p u v)
include hB

/-- `(d𝐑)dB, 𝐑 dTB, 𝒜 𝐑 dB, a 𝐑 TB` -/
theorem row_one : Splits C (fluxSize C B) (sourceSize C B)
    (productBound IndexR (Fin 3 × IndexA) + (1 + (1 + 1))) (tableOne C B) := by
  obtain ⟨-,-,hF,hR,ha,-⟩ := fields_smooth C
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hd := hb.grad (C := C)
  have hT := hb.time (C := C)
  have hdd (p : M) : arrayNorm (grad C (grad C (matrices B)) p) ≤ lowU C B p :=
    (jet_two C (matrices B) p).ge.trans le_U.2.2.2.2.1
  exact (Splits.UX hd hR (fun _ => dB_le) hdd fun _ => le_U.2.1).joined
    ((Splits.UU hR hT.grad (fun _ => le_U.2.1) fun _ => le_U.2.2.2.2.2.1).joined
      ((Splits.YUX hF hR hd (fun _ => full_le) (fun _ => le_U.2.1) fun _ => dB_le).joined
        (Splits.XUY ha hR hT (fun _ => a_le) (fun _ => le_U.2.1) fun _ => TB_le)))

/-- `dTA dB, dA dTB, a TA dB, 𝒜 dA dB, a dA TB` -/
theorem row_two : Splits C (fluxSize C B) (sourceSize C B)
    (productBound IndexA (Fin 3 × IndexA) + (1 + (1 + (1 + 1)))) (tableTwo C B) := by
  obtain ⟨hA,-,hF,-,ha,-⟩ := fields_smooth C
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hd := hb.grad (C := C)
  have hT := hb.time (C := C)
  have hTA := hA.time (C := C)
  have hdA := hA.grad (C := C)
  have hdd (p : M) : arrayNorm (grad C (grad C (matrices B)) p) ≤ lowU C B p :=
    (jet_two C (matrices B) p).ge.trans le_U.2.2.2.2.1
  exact (Splits.UX hd hTA (fun _ => dB_le) hdd fun _ => le_U.2.2.2.1).joined
    ((Splits.UU hdA hT.grad (fun _ => le_U.2.2.1) fun _ => le_U.2.2.2.2.2.1).joined
      ((Splits.XUY ha hTA hd (fun _ => a_le) (fun _ => le_U.2.2.2.1) fun _ =>
          dB_le.trans X_le).joined
        ((Splits.YUX hF hdA hd (fun _ => full_le) (fun _ => le_U.2.2.1) fun _ => dB_le).joined
          (Splits.XUY ha hdA hT (fun _ => a_le) (fun _ => le_U.2.2.1) fun _ => TB_le))))

set_option synthInstance.maxSize 1024 in
/-- `TA d²B, A d²TB, A da TB, A a dTB, A d𝒜 dB, A 𝒜 d²B, A a²TB, A a 𝒜 dB` -/
theorem row_three : Splits C (fluxSize C B) (sourceSize C B)
    (1 + (jetBound IndexA IndexA + (1 + (1 + (1 + (1 + (1 + 1))))))) (tableThree C B) := by
  obtain ⟨hA,-,hF,-,ha,-⟩ := fields_smooth C
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hd := hb.grad (C := C)
  have hT := hb.time (C := C)
  have hTA := hA.time (C := C)
  refine (Splits.UU hTA (hb.jet 2) (fun _ => le_U.2.2.2.1) fun _ => le_U.2.2.2.2.1).joined
    ((Splits.XJ hA hT (fun _ => A_le) (fun _ => le_U.2.2.1) fun _ => le_U.2.2.2.2.2.1).joined
      ((Splits.plain (hA.tensor (ha.grad.tensor hT)) (fun _ => fluxSize_nonneg) fun p => ?_).joined
        ((Splits.XYU hA ha hT.grad (fun _ => A_le) (fun _ => a_le.trans X_le) fun _ =>
            le_U.2.2.2.2.2.1).joined
          ((Splits.plain (hA.tensor (hF.grad.tensor hd)) (fun _ => fluxSize_nonneg)
              fun p => ?_).joined
            ((Splits.XYU hA hF (hb.jet 2) (fun _ => A_le) (fun _ => full_le) fun _ =>
                le_U.2.2.2.2.1).joined
              ((Splits.XXYY hA ha ha hT (fun _ => A_le) (fun _ => a_le) (fun _ =>
                  a_le.trans X_le) fun _ => TB_le).1.joined
                (Splits.XXYY hA ha hF hd (fun _ => A_le) (fun _ => a_le) (fun _ => full_le)
                  fun _ => dB_le.trans X_le).1))))))
  · rw [tensor_length,tensor_length,← mul_assoc]
    refine le_trans ?_ (le_source (C := C) (B := B) (p := p)).2.2.2
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (acceleration_gradient_le C p)
      (arrayNorm_nonneg _)) TB_le (arrayNorm_nonneg _) (mul_nonneg (arrayNorm_nonneg _)
        (arrayNorm_nonneg _))).trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (mul_nonneg lowX_nonneg lowY_nonneg) le_U.1
  · rw [tensor_length,tensor_length]
    refine le_trans ?_ (le_source (C := C) (B := B) (p := p)).2.2.2
    have h₁ : arrayNorm (spatialField C p) * (arrayNorm (grad C (spatialField C) p) *
        arrayNorm (grad C (matrices B) p)) ≤ lowX C B p * lowY C B p * lowU C B p := by
      rw [mul_comm (arrayNorm (grad C (spatialField C) p)),← mul_assoc]
      exact mul_le_mul (mul_le_mul A_le (dB_le.trans X_le) (arrayNorm_nonneg _) lowX_nonneg)
        le_U.2.2.1 (arrayNorm_nonneg _) (mul_nonneg lowX_nonneg lowY_nonneg)
    have h₂ : arrayNorm (spatialField C p) * (arrayNorm (grad C (temporalField C) p) *
        arrayNorm (grad C (matrices B) p)) ≤ arrayNorm (spatialField C p) *
          arrayNorm (grad C (temporalField C) p) * lowY C B p := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (dB_le.trans X_le)
        (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
    refine le_trans ?_ (add_le_add h₁ h₂)
    rw [← mul_add,← add_mul,add_comm (arrayNorm (grad C (spatialField C) p))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (connection_gradient_le C p)
      (arrayNorm_nonneg _)) (arrayNorm_nonneg _)

/-- `A TA dB, A²dTB, A²a TB, A²𝒜 dB` -/
theorem row_four : Splits C (fluxSize C B) (sourceSize C B) (1 + (1 + (1 + 1)))
    (tableFour C B) := by
  obtain ⟨hA,-,hF,-,ha,-⟩ := fields_smooth C
  have hb : SmoothArray I (matrices B) := fun a => hB a.1 a.2.1 a.2.2
  have hd := hb.grad (C := C)
  have hT := hb.time (C := C)
  have hTA := hA.time (C := C)
  exact (Splits.XUY hA hTA hd (fun _ => A_le) (fun _ => le_U.2.2.2.1) fun _ =>
      dB_le.trans X_le).joined
    ((Splits.XXU hA hA hT.grad (fun _ => A_le) (fun _ => A_le) fun _ => le_U.2.2.2.2.2.1).joined
      ((Splits.XXYY hA hA ha hT (fun _ => A_le) (fun _ => A_le) (fun _ => a_le.trans X_le)
          fun _ => TB_le).2.joined
        (Splits.XXYY hA hA hF hd (fun _ => A_le) (fun _ => A_le) (fun _ => full_le)
          fun _ => dB_le.trans X_le).2))

omit hB in
/-- `TA dA, A dTA, A a TA, A 𝒜 dA` -/
theorem row_five : Splits C (fluxSize C B) (sourceSize C B)
    (1 + (rightBound IndexA IndexA + (1 + 1))) (tableFive C) := by
  obtain ⟨hA,-,hF,-,ha,-⟩ := fields_smooth C
  have hTA := hA.time (C := C)
  have hdA := hA.grad (C := C)
  exact (Splits.UU hTA hdA (fun _ => le_U.2.2.2.1) fun _ => le_U.2.2.1).joined
    ((Splits.XU hA hTA (fun _ => A_le) (fun _ => le_U.2.2.1) fun _ => le_U.2.2.2.1).joined
      ((Splits.XYU hA ha hTA (fun _ => A_le) (fun _ => a_le.trans X_le) fun _ =>
          le_U.2.2.2.1).joined
        (Splits.XYU hA hF hdA (fun _ => A_le) (fun _ => full_le) fun _ => le_U.2.2.1)))

end Rows

/-! ### The commutator with the Laplacian -/

section Commutator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
  (C : Setting I g t) {κ : Type*}

/-- The terms `k d²U`, `k r dU`, `a · dV`, `k² V` and `k a dU` in `ΔV - TΔU` for `V = TU`. The third
one is contracted. -/
def sourceList (U V : M → κ → ℝ) := joined (tensorField (secondField C) (jet C 2 U))
  (joined (tensorField (secondField C) (tensorField (spatialField C) (grad C U)))
    (joined (fun p b => ∑ i, C.a i p * grad C V p (i,b))
      (joined (tensorField (secondField C) (tensorField (secondField C) V))
        (tensorField (secondField C) (tensorField (accelerationField C) (grad C U))))))

/-- The coefficients of these terms. -/
def sourceSum : ((Fin 3 × Fin 3) × (Fin 2 → Fin 3) × κ ⊕ ((Fin 3 × Fin 3) ×
    (Fin 3 × Fin 4 × Fin 4) × Fin 3 × κ ⊕ (κ ⊕ ((Fin 3 × Fin 3) ×
      (Fin 3 × Fin 3) × κ ⊕ (Fin 3 × Fin 3) × Fin 3 × Fin 3 × κ))) → ℝ) →ₗ[ℝ] κ → ℝ :=
  (-2:ℝ) • gather (fun (a : Fin 3 × Fin 3) b => .inl (a,(![a.1,a.2],b))) +
  (2:ℝ) • gather (fun (a : Fin 3 × Fin 3 × Fin 3) b =>
    .inr (.inl ((a.1,a.2.1),(a.1,a.2.2.succ,a.2.1.succ),(a.2.2,b)))) +
  (-2:ℝ) • LinearMap.funLeft ℝ ℝ (fun b => .inr (.inr (.inl b))) +
  (-1:ℝ) • gather (fun (a : Fin 3 × Fin 3) b => .inr (.inr (.inr (.inl (a,(a,b)))))) +
  (-2:ℝ) • gather (fun (a : Fin 3 × Fin 3) b => .inr (.inr (.inr (.inr (a,(a.1,(a.2,b)))))))

/-- The commutator of the normal derivative with the Laplacian. -/
theorem source_list (hv : C.metric.Vacuum) {U : M → κ → ℝ} (hU : SmoothArray I U) (p : M) :
    lapField C (time C U) p =
      time C (lapField C U) p + sourceSum (sourceList C U (time C U) p) := by
  refine (commutator_list C hv hU p).trans (congrArg _ (funext fun b => ?_))
  simp only [commutatorSum,sourceSum,LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,
    Pi.smul_apply,gather_apply]
  rfl

theorem row_commutator (hv : C.metric.Vacuum) {B : Fin 3 → M → Mat}
    (hB : ∀ l u v, SmoothScalar I fun p => B l p u v) : Splits C (fluxSize C B) (sourceSize C B)
      (jetBound (Fin 3 × Fin 3) IndexA + (1 + (1 + (1 + 1))))
        (sourceList C (curlError C B) (time C (curlError C B))) := by
  obtain ⟨hA,-,-,-,ha,-⟩ := fields_smooth C
  have hE := curlError_smooth C hB
  have hw := hE.time (C := C)
  have hk := secondField_smooth C
  refine (Splits.XJ hk hE (fun _ => k_le) (fun p => (second_gradient_le C p).trans le_U.2.2.1)
      fun _ => le_U.2.2.2.2.2.2.2).joined
    ((Splits.XYU hk hA hE.grad (fun _ => k_le) (fun _ => A_le.trans X_le) fun _ =>
        le_U.2.2.2.2.2.2.2).joined
      ((Splits.acceleration hv hw (fun p => ?_) fun p => ?_).joined
        ((Splits.XYU hk hk hw (fun _ => k_le) (fun _ => k_le.trans X_le) fun _ =>
            le_U.2.2.2.2.2.2.1).joined
          (Splits.XYU hk ha hE.grad (fun _ => k_le) (fun _ => a_le.trans X_le) fun _ =>
            le_U.2.2.2.2.2.2.2))))
  · exact mul_le_mul a_le le_U.2.2.2.2.2.2.1 (arrayNorm_nonneg _) lowX_nonneg
  · refine le_trans ?_ (le_source (C := C) (B := B) (p := p)).2.1
    refine mul_le_mul ?_ le_U.2.2.2.2.2.2.1 (arrayNorm_nonneg _)
      (mul_nonneg lowX_nonneg lowY_nonneg)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (X_le (C := C) (B := B) (p := p)) lowX_nonneg)
    have h₁ := arrayNorm_nonneg (secondField C p)
    have h₂ := arrayNorm_nonneg (accelerationField C p)
    have h₃ : arrayNorm (secondField C p) + arrayNorm (accelerationField C p) ≤ lowX C B p := by
      rw [lowX,add_assoc]
      exact le_add_of_nonneg_left (add_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
    nlinarith [mul_le_mul h₃ h₃ (add_nonneg h₁ h₂) lowX_nonneg,mul_nonneg h₁ h₂]

end Commutator

set_option synthInstance.maxSize 1024 in
/-- **The differentiated equation in divergence form.** The constant is chosen before the slab and
the potential. -/
theorem source_splits : ∃ c : ℝ, 0 ≤ c ∧
    ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
      {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
      (C : Setting I g t) {B : Fin 3 → M → Mat}, C.metric.Vacuum → C.Coulomb →
      (∀ l u v, SmoothScalar I fun p => B l p u v) →
      (∀ l u v p, C.lap (fun q => B l q u v) p = -curlA C l p u v) →
      Splits C (fluxSize C B) (sourceSize C B) c (lapField C (time C (curlError C B))) := by
  obtain ⟨_,_,_,_,_,_,_,Ψ₁,Ψ₂,Ψ₃,Ψ₄,Ψ₅,hΨ⟩ := temporal_remainder_source.{u₁,u₂,u₃}
  suffices h : ∃ c : ℝ, ∀ {E : Type u₁} {H : Type u₂} {M : Type u₃} [NormedAddCommGroup E]
      [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M]
      [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M}
      {t : M → ℝ} (C : Setting I g t) {B : Fin 3 → M → Mat}, C.metric.Vacuum → C.Coulomb →
      (∀ l u v, SmoothScalar I fun p => B l p u v) →
      (∀ l u v p, C.lap (fun q => B l q u v) p = -curlA C l p u v) →
      Splits C (fluxSize C B) (sourceSize C B) c (lapField C (time C (curlError C B))) by
    obtain ⟨c,h⟩ := h
    refine ⟨max c 0,le_max_right _ _,fun C _ hv hc hB he => (h C hv hc hB he).mono (le_max_left _ _)
      (fun _ => fluxSize_nonneg) fun _ => ?_⟩
    exact (mul_nonneg le_U.1 le_U.1).trans le_source.1
  apply Exists.intro
  intro E H M _ _ _ _ _ _ I _ g t C B hv hc hB he
  have hs : lapField C (time C (curlError C B)) = fun p =>
      Ψ₁ (tableOne C B p) + Ψ₂ (tableTwo C B p) + Ψ₃ (tableThree C B p) + Ψ₄ (tableFour C B p) +
        Ψ₅ (tableFive C p) + sourceSum (sourceList C (curlError C B) (time C (curlError C B)) p) :=
    funext fun p => (source_list C hv (curlError_smooth C hB) p).trans
      (congrArg (· + _) (hΨ C hv hc hB he p).2.2.2.2.2.2.2.2)
  rw [hs]
  exact (((((row_one C hB).linear Ψ₁).add ((row_two C hB).linear Ψ₂)).add
    ((row_three C hB).linear Ψ₃)).add ((row_four C hB).linear Ψ₄)).add
      ((row_five C (B := B)).linear Ψ₅) |>.add ((row_commutator C hv hB).linear sourceSum)

end Curvature.Cartan.Remainder
