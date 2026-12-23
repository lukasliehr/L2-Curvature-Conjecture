import Curvature.Recovery.Datum.ScreenTime
import Curvature.Recovery.Datum.SignedCoarea

/-!
# The coarea estimate for an antisymmetric contraction

Lemma `st:fd178-1:skew`. For a constant skew matrix `Ω` and the unit normal `N` of a section one
has `Σ N^p Ω^{pj} d_jψ = Σ N^p Ω^{pj} (∇_Pψ)^j`, since the normal component of the gradient drops
out. The signed coarea estimate with the fields `U^p = Σ_j Ω^{pj} d_jψ` then uses only the section
gradient of `ψ` on the faces. The signed data of `χ` may refer to any orthonormal spatial frame.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ContDiff ENNReal Manifold Topology
noncomputable section

universe u₁ u₂ u₃

namespace Curvature.Recovery

open Connection (Setting)
open DivCurl (arrayNorm arrayNorm_nonneg)

/-! ### Frames -/

section Frame

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] {I : ModelWithCorners ℝ E H} [ChartedSpace H M] {g : BilinearField I M}
  {t : M → ℝ}

/-- Signed derivative data in one spatial frame are data in every other spatial frame, with the same
labels, signs, births, coefficients and budget. -/
def SignedData.reframe [MeasurableSpace M] {Φ : SignedPhases I g t} {μ : Measure M}
    {e e' : Fin 3 → ∀ p : M, TangentSpace I p} {J K : Set ℝ} {U : M → ℝ}
    (D : SignedData Φ μ e J K U) (c : M → Fin 3 → Fin 3 → ℝ)
    (h : ∀ i p, e' i p = ∑ a, c p i a • e a p) : SignedData Φ μ e' J K U :=
  { D with
    identity := by
      filter_upwards [D.contraction] with p hp i
      obtain ⟨h₁,h₂⟩ := hp (c p i)
      rw [h i p]
      refine ⟨h₁,h₂ ▸ ?_⟩
      rw [map_sum]
      simp only [map_smul,smul_eq_mul] }

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- The adapted frame in terms of another orthonormal frame of the tangent spaces of the leaves. -/
theorem spatial_frame_expansion (C : Setting I g t) {e : Fin 3 → ∀ p : M, TangentSpace I p} (p : M)
    (ht : ∀ i, mvfderiv I t p (e i p) = 0)
    (ho : ∀ i j, g p (e i p) (e j p) = if i = j then 1 else 0) (i : Fin 3) :
    C.e i.succ p = ∑ a, g p (C.e i.succ p) (e a p) • e a p := by
  let O : Matrix (Fin 3) (Fin 3) ℝ := .of fun a b => g p (e a p) (C.e b.succ p)
  have h₀ (a : Fin 3) : g p (C.e 0 p) (e a p) = 0 := by
    rw [C.e_zero,normal,map_smul,smul_apply,smul_eq_mul,C.metric.gradient_pairing,ht,mul_zero]
  have he (a : Fin 3) : e a p = ∑ b, O a b • C.e b.succ p := ProductSlab.frame_expand C (h₀ a)
  have hO : O * O.transpose = 1 := by
    ext a b
    rw [Matrix.mul_apply,Matrix.one_apply,← ho a b]
    conv_rhs => rw [he b,map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul,smul_eq_mul,mul_comm]
    rfl
  have hO' : O.transpose * O = 1 := mul_eq_one_comm.mp hO
  have hi (b : Fin 3) : ∑ a, O a i * O a b = if i = b then 1 else 0 := by
    have h := congrFun (congrFun hO' i) b
    rwa [Matrix.mul_apply,Matrix.one_apply] at h
  calc C.e i.succ p = ∑ b, (∑ a, O a i * O a b) • C.e b.succ p := by
        simp only [hi,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
    _ = ∑ a, O a i • ∑ b, O a b • C.e b.succ p := by
        simp only [Finset.sum_smul,Finset.smul_sum,smul_smul]
        exact Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun a _ => by
        rw [← he a]
        exact congrArg (· • e a p) (C.metric.symm p _ _)

end Frame

/-! ### The contraction with a skew matrix -/

/-- The Cauchy--Schwarz inequality for a bilinear contraction. -/
theorem contraction_le_length (Ω : Fin 3 → Fin 3 → ℝ) (n s : Fin 3 → ℝ) :
    |∑ i, ∑ j, n i * (Ω i j * s j)| ≤
      arrayNorm (fun a : Fin 3 × Fin 3 => Ω a.1 a.2) * (arrayNorm n * arrayNorm s) := by
  have h₁ : ∑ i, ∑ j, n i * (Ω i j * s j) =
      ∑ a : Fin 3 × Fin 3, Ω a.1 a.2 * (n a.1 * s a.2) := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have h₂ : arrayNorm (fun a : Fin 3 × Fin 3 => n a.1 * s a.2) = arrayNorm n * arrayNorm s :=
    tensor_length (M := Unit) (fun _ => n) (fun _ => s) ()
  rw [h₁,← h₂]
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (arrayNorm_nonneg _) (arrayNorm_nonneg _))
  rw [mul_pow,DivCurl.arrayNorm_sq,DivCurl.arrayNorm_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

namespace ForcingModel

variable {κ : ForcingConstants} {m : ℕ} (x : ForcingModel.{u₁,u₂,u₃} κ m)

/-- The normal component of the gradient drops out of the contraction with a skew matrix. -/
theorem skew_normal {Ω : Fin 3 → Fin 3 → ℝ} (hΩ : ∀ i j, Ω i j = -Ω j i) (ψ : x.M → ℝ)
    (y : FaceLabel) (p : x.M) :
    |x.Φ.normalPart (fun a q => x.C.e a.succ q) (fun i q => ∑ j, Ω i j * x.C.d ψ q j) y.1 y.2.1 p| ≤
      arrayNorm (fun a : Fin 3 × Fin 3 => Ω a.1 a.2) *
        arrayNorm (screenArray x.C (x.null y) (single ψ) p) := by
  let h := x.null y
  let n (i : Fin 3) : ℝ := x.g p (x.Φ.N y.1 p y.2.1) (x.C.e i.succ p)
  let r : ℝ := mvfderiv x.I ψ p (h.N p)
  have hT : x.g p (x.C.e 0 p) (h.N p) = 0 := by
    rw [x.C.e_zero]
    exact h.N_perp p
  have hN : h.N p = y.1.val • x.Φ.N y.1 p y.2.1 :=
    (x.Φ.fields (x.P.slab.temporal x.P.long) x.C.clock y.1 y.2.1 p).1
  have hs : y.1.val ^ 2 = 1 := by
    rcases y.1.property with h | h <;> rw [h] <;> norm_num
  have hn (i : Fin 3) : x.g p (h.N p) (x.C.e i.succ p) = y.1.val * n i := by
    rw [hN,map_smul,smul_apply,smul_eq_mul]
  have h₁ : arrayNorm n = 1 := by
    have h₂ := (ProductSlab.frame_square x.C hT).symm.trans (h.N_unit p)
    simp only [hn,mul_pow,hs,one_mul] at h₂
    exact (congrArg Real.sqrt h₂).trans Real.sqrt_one
  let s (j : Fin 3) : ℝ := x.C.d ψ p j - x.g p (h.N p) (x.C.e j.succ p) * r
  have h₃ : arrayNorm (screenArray x.C h (single ψ) p) = arrayNorm s := by
    refine congrArg Real.sqrt ?_
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => Fintype.sum_unique _
  have h₄ : ∑ i, ∑ j, n i * (Ω i j * n j) = 0 := by
    have h₅ : ∑ i, ∑ j, n i * (Ω i j * n j) = -∑ i, ∑ j, n i * (Ω i j * n j) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hΩ i j]
      ring
    linarith
  have h₅ : x.Φ.normalPart (fun a q => x.C.e a.succ q) (fun i q => ∑ j, Ω i j * x.C.d ψ q j)
      y.1 y.2.1 p = ∑ i, ∑ j, n i * (Ω i j * s j) := by
    have h₆ : ∑ i, ∑ j, n i * (Ω i j * s j) = ∑ i, ∑ j, n i * (Ω i j * x.C.d ψ p j) -
        y.1.val * r * ∑ i, ∑ j, n i * (Ω i j * n j) := by
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [s,hn]
      ring
    rw [h₆,h₄,mul_zero,sub_zero]
    exact Finset.sum_congr rfl fun i _ => (smul_eq_mul _ _).trans (Finset.mul_sum _ _ _)
  rw [h₅,h₃]
  simpa only [h₁,one_mul] using contraction_le_length Ω n s

/-- **Lemma** `st:fd178-1:skew`. Let `χ` be a smooth scalar with signed derivative data over the cut
for the two phases of the datum, in any orthonormal spatial frame `e`. For a smooth scalar `ψ` and a
constant skew matrix `Ω` the norm of `Σ Ω^{pj} d_pχ d_jψ` in `L²(dV)` is at most
`2√2 π √K |Ω| P(χ) sup_H ‖∇_Pψ‖_{L²(H)}`. The estimate also holds if the supremum is infinite. -/
theorem skew_coarea {χ ψ : x.M → ℝ} {e : Fin 3 → ∀ p : x.M, TangentSpace x.I p}
    (D : SignedData x.Φ.toSignedPhases (x.P.slab.slabVolume x.P.long) e x.P.J.carrier
      (Icc x.K.left x.K.right) χ) (ht : ∀ p i, mvfderiv x.I x.t p (e i p) = 0)
    (ho : ∀ p i j, x.g p (e i p) (e j p) = if i = j then 1 else 0) (hψ : SmoothScalar x.I ψ)
    {Ω : Fin 3 → Fin 3 → ℝ} (hΩ : ∀ i j, Ω i j = -Ω j i) :
    x.leaves.bulk (single fun p => ∑ i, ∑ j, Ω i j * x.C.d χ p i * x.C.d ψ p j) ≤
      ENNReal.ofReal (2 * √2 * Real.pi * √κ.phase * arrayNorm fun a : Fin 3 × Fin 3 => Ω a.1 a.2) *
        ENNReal.ofReal D.budget *
          ⨆ y : FaceLabel, eLpNorm (x.Φ.sectionLength y.1 y.2.1 (single ψ)) 2 (x.face y) := by
  let D' := D.reframe (e' := fun a p => x.C.e a.succ p)
    (fun p i a => x.g p (x.C.e i.succ p) (e a p))
      fun i p => spatial_frame_expansion x.C p (ht p) (ho p) i
  have hd {f : x.M → ℝ} (hf : SmoothScalar x.I f) (i : Fin 3) : SmoothScalar x.I fun p =>
      x.C.d f p i := hf.directional (x.C.smooth i.succ)
  have hQ (i : Fin 3) : SmoothScalar x.I fun p => ∑ j, Ω i j * x.C.d ψ p j :=
    .sum _ fun j => smooth_multiple _ (hd hψ j)
  have hF : SmoothScalar x.I fun p => ∑ i, ∑ j, Ω i j * x.C.d χ p i * x.C.d ψ p j :=
    .sum _ fun i => .sum _ fun j => (smooth_multiple _ (hd D.smooth i)).mul (hd hψ j)
  have h := x.P.slab.cut_coarea x.P.long (F := ℝ) (Φ := x.Φ) (K := x.K) D'
    (Q := fun i p => ∑ j, Ω i j * x.C.d ψ p j)
    (L := ENNReal.ofReal (arrayNorm fun a : Fin 3 × Fin 3 => Ω a.1 a.2) *
      ⨆ y : FaceLabel, eLpNorm (x.Φ.sectionLength y.1 y.2.1 (single ψ)) 2 (x.face y))
    (k := κ.phase) (fun i => (hQ i).mdifferentiable.continuous.measurable) (fun σ θ v => ?_)
      fun σ θ p _ => ?_
  · have hU : SmoothArray x.I
        (single fun p => ∑ i, ∑ j, Ω i j * x.C.d χ p i * x.C.d ψ p j) := fun _ => hF
    rw [FramedSlab.bulk_over x.P.slab x.P.long x.K hU.measurable]
    refine (le_of_eq ?_).trans (h.trans_eq ?_)
    · refine Eq.trans ?_ (eLpNorm_norm _)
      refine congrArg (eLpNorm · 2 _) (funext fun p => (single_length _ p).trans ?_)
      refine congrArg abs (Finset.sum_congr rfl fun i _ => ?_)
      rw [smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        change _ = x.C.d χ p i * (Ω i j * x.C.d ψ p j)
        ring
    · change _ * _ * ENNReal.ofReal D.budget = _
      rw [ENNReal.ofReal_mul (q := arrayNorm fun a : Fin 3 × Fin 3 => Ω a.1 a.2) (by positivity)]
      ring
  · refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (.of_forall fun p => ?_) 2).trans
      (mul_le_mul_right (le_iSup (fun y : FaceLabel =>
        eLpNorm (x.Φ.sectionLength y.1 y.2.1 (single ψ)) 2 (x.face y)) (σ,θ,v)) _)
    rw [x.section_length (σ,θ,v),Real.norm_eq_abs,Real.norm_of_nonneg (arrayNorm_nonneg _)]
    exact x.skew_normal hΩ ψ (σ,θ,v) p
  · have hb := ((x.datum.phases σ).null_lapse p θ).1
    exact inv_le_of_inv_le₀ (zero_lt_one.trans_le (x.datum.phases σ).one_le) hb

/-- The estimate for signed data in the frame of the datum, as for the entries of `d^j B`. -/
theorem skew_coarea_adapted {χ ψ : x.M → ℝ}
    (D : SignedData x.Φ.toSignedPhases (x.P.slab.slabVolume x.P.long) (fun a p => x.C.e a.succ p)
      x.P.J.carrier (Icc x.K.left x.K.right) χ) (hψ : SmoothScalar x.I ψ)
    {Ω : Fin 3 → Fin 3 → ℝ} (hΩ : ∀ i j, Ω i j = -Ω j i) :
    x.leaves.bulk (single fun p => ∑ i, ∑ j, Ω i j * x.C.d χ p i * x.C.d ψ p j) ≤
      ENNReal.ofReal (2 * √2 * Real.pi * √κ.phase * arrayNorm fun a : Fin 3 × Fin 3 => Ω a.1 a.2) *
        ENNReal.ofReal D.budget *
          ⨆ y : FaceLabel, eLpNorm (x.Φ.sectionLength y.1 y.2.1 (single ψ)) 2 (x.face y) :=
  x.skew_coarea D (fun p i => x.C.e_clock i p) (fun p i j => (x.C.gram p i.succ j.succ).trans
    (by simp [Connection.sign_succ])) hψ hΩ

end ForcingModel

end Curvature.Recovery
