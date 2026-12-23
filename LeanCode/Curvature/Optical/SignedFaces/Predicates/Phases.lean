import Curvature.Optical.SignedFaces.Predicates.Weak
import Curvature.Optical.SignedFaces.Predicates.Conditions
import Curvature.Strategy.SignedFamily.Pair

/-!
# The properties of a pair of fixed phases

`st:fd149-2:predicates`. For two fixed phases with comparison `K` on a framed slab over `[0,T]` the
signed family with the birth `r < T` satisfies (P1)–(P4). The bound of (P1) is `K`. The trace
inequalities of (P2), (P3) and (P4) have the constant of the fixed embeddings. The derivative bound
in (P2) is an assumption on the full faces.
-/

open Filter MeasureTheory Module Set Manifold IsManifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature

section Components

open Optical.Section.Critical (arrayRate)

variable {F K N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace K] [TopologicalSpace N] [ChartedSpace K N] {J : ModelWithCorners ℝ F K}
    [IsManifold J ∞ N] {g : BilinearField J N}

/-- The square-sum length of the derivative of an array is computed from its entries. -/
theorem Optical.Section.Critical.arrayRate_components (hg : IsRiemannian J g) {ι : Type*}
    [Fintype ι] {U : ι → N → ℝ} (hU : ∀ i, ContMDiff J 𝓘(ℝ,ℝ) ∞ (U i)) (p : N) :
    arrayRate hg (fun q => (WithLp.toLp 2 fun i => U i q : EuclideanSpace ℝ ι)) p =
      √(∑ i, arrayRate hg (U i) p ^ 2) := by
  let V : N → EuclideanSpace ℝ ι := fun q => WithLp.toLp 2 fun i => U i q
  have hV : MDifferentiableAt J 𝓘(ℝ,EuclideanSpace ℝ ι) V p := by
    have h : ContMDiff J 𝓘(ℝ,ι → ℝ) ∞ fun q i => U i q := contMDiff_pi_space.mpr hU
    exact ((EuclideanSpace.equiv ι ℝ).symm.contDiff.contMDiff.comp h).mdifferentiable (by simp) p
  have hd (i : ι) (w : TangentSpace J p) : mvfderiv J V p w i = mvfderiv J (U i) p w := by
    let P : EuclideanSpace ℝ ι →L[ℝ] ℝ := EuclideanSpace.proj i
    have h := mfderiv_comp_apply p (g := P) (f := V) P.mdifferentiableAt hV w
    rw [P.mfderiv_eq] at h
    exact h.symm
  have h₂ (i : ι) : arrayRate hg (U i) p ^ 2 =
      ∑ k, mvfderiv J (U i) p ((hg.exists_ortho p).choose k) ^ 2 := by
    rw [arrayRate,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact Finset.sum_congr rfl fun k _ => by rw [Real.norm_eq_abs,sq_abs]
  simp only [h₂]
  rw [Finset.sum_comm]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
  change ‖mvfderiv J V p _‖ ^ 2 = _
  rw [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [hd,Real.norm_eq_abs,sq_abs]

end Components

namespace Strategy.PhaseSlab

open Angular (Sphere planeAt)
open Coarea (leaf_countable)
open Harmonic (X)
open Optical (FixedPhase)
open Optical.FixedPhase (traceConstant)
open Optical.Section.Critical (GradientConstant HalfConstant arrayRate arrayRate_components)
open Optical.ShortNull.LeafChart (arrayRate_scalar)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

universe u

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField (𝓡∂ 4) M} {t : M → ℝ} {T : ℝ} {hT : 0 < T}
    [∀ s : Time.Domain.closedInterval hT, ChartedSpace X (Leaf (Time.Domain.closedInterval hT) t s)]
    [∀ s : Time.Domain.closedInterval hT,
      IsManifold 𝓘(ℝ,X) ∞ (Leaf (Time.Domain.closedInterval hT) t s)]
    [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [T2Space M]
    (P : PhaseSlab g t hT) {u : Sign → M × Sphere → ℝ}

section Level

variable (hu : ∀ σ : Sign, Strichartz.Phase A₄ g t σ.val (u σ)) {r : ℝ} (hr : r ∈ Ico 0 T)
    (σ : Sign) (θ : Sphere) (v : ℝ)

/-- The faces of the pair are the full levels over `[r,T]`. -/
theorem pair_range : range ((P.pair hu ⟨hr.1,hr.2.le⟩).face (γ := σ) θ hr.2 v).j =
    {p | t p ∈ Icc r T ∧ u σ (p,θ) = v} := by
  refine (SignedFamily.face_range _ θ hr.2 v).trans ?_
  ext p
  exact ⟨fun hp => ⟨⟨hp.1,(P.space.slab.values p).2⟩,hp.2⟩,fun hp => ⟨hp.1.1,hp.2⟩⟩

end Level

variable {N : Type*} [TopologicalSpace N] [ChartedSpace X N] [IsManifold 𝓘(ℝ,X) ∞ N]
    {o : Sign → DivCurl.TimeOrientation A₄ g} {Φ : Sign → ℝ × N → M} {K S₁ S₂ : ℝ}
    (h : ∀ σ : Sign, FixedPhase (V := X) A₄ g (Time.Domain.closedInterval hT) t
      (Leaf (Time.Domain.closedInterval hT) t) (inclusion (Time.Domain.closedInterval hT) t) (o σ)
      (Φ σ) σ.val (u σ) 0 T K) {r : ℝ} (hr : r ∈ Ico 0 T)

section Arrays

variable (σ : Sign) (θ : Sphere) (e : OrthonormalBasis (Fin 2) ℝ (planeAt θ)) (v : ℝ)

/-- The face measure of the pair is the measure of the fixed chart. -/
theorem pair_measure (hs : Icc r T ⊆ (Time.Domain.closedInterval hT).carrier) :
    (P.pair (fun σ => (h σ).phase) ⟨hr.1,hr.2.le⟩).faceMeasure σ θ v =
      ((h σ).nullSlab θ e hs v hr.2).nullMeasure := by
  rw [← SignedFamily.face_measure _ θ hr.2 v]
  exact Atoms.NullFace.measure_slab _ _ (P.pair_range (fun σ => (h σ).phase) hr σ θ v)

variable {ι : Type} [Fintype ι] {U : ι → M → ℝ}

omit [T2Space M] [IsManifold 𝓘(ℝ,X) ∞ N] in
/-- The two slice norms of an array are those of the Euclidean valued map. -/
theorem array_sizes {s : Time.Domain.closedInterval hT}
    (hU : ∀ i, ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (U i ∘ inclusion _ t s)) (q : ℝ≥0∞) :
    let V : M → EuclideanSpace ℝ ι := fun p => WithLp.toLp 2 fun i => U i p
    eLpNorm (V ∘ inclusion _ t s) 2
        ((h σ).sliceVolume (EuclideanSpace.basisFun (Fin 3) ℝ) s) = P.size 2 U s ∧
      eLpNorm (arrayRate ((h σ).slab.slice_metric s) (V ∘ inclusion _ t s)) q
        ((h σ).sliceVolume (EuclideanSpace.basisFun (Fin 3) ℝ) s) = P.differentialSize q U s := by
  intro V
  constructor
  · refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    refine ((Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans ?_).symm
    exact DivCurl.arrayNorm_eq _
  · refine congrArg (fun f => eLpNorm f q _) (funext fun x => ?_)
    refine (arrayRate_components ((h σ).slab.slice_metric s) hU x).trans ?_
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ?_)
    refine (arrayRate_scalar ((h σ).slab.slice_metric s) _ x).trans ?_
    exact (congrFun (Atoms.Face.gradientLength_eq (h σ) s (U i ∘ inclusion _ t s)) x).symm

include e in
/-- (P3) for a pair of fixed phases. -/
theorem pair_array (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂)
    (hU : ∀ i, ContMDiffOn A₄ 𝓘(ℝ,ℝ) ∞ (U i) {p | r ≤ t p}) :
    let F := P.pair (fun σ => (h σ).phase) ⟨hr.1,hr.2.le⟩
    eLpNorm (fun p => DivCurl.arrayNorm fun i => U i p) 2 (F.faceMeasure σ θ v) ≤
        ENNReal.ofReal (traceConstant S₁ S₂ K) * F.stripSize σ (3/2) U ∧
      ∀ p ∈ Icc (2 : ℝ≥0∞) 4,
        eLpNorm (fun p => DivCurl.arrayNorm fun i => U i p) p (F.faceMeasure σ θ v) ≤
          ENNReal.ofReal (traceConstant S₁ S₂ K) * F.stripSize σ 2 U := by
  intro F
  haveI := leaf_countable (J := Time.Domain.closedInterval hT) (t := t)
  let V : M → EuclideanSpace ℝ ι := fun p => WithLp.toLp 2 fun i => U i p
  have hs : Icc r T ⊆ (Time.Domain.closedInterval hT).carrier := Icc_subset_Icc_left hr.1
  have hc (s : Time.Domain.closedInterval hT) (hs : r ≤ s.val) (i : ι) :
      ContMDiff S₃ 𝓘(ℝ,ℝ) ∞ (U i ∘ inclusion _ t s) := by
    have hi : ContMDiff S₃ A₄ ∞ (inclusion (Time.Domain.closedInterval hT) t s) :=
      (h σ).slab.smooth s
    exact contMDiffOn_univ.mp ((hU i).comp hi.contMDiffOn fun x _ => hs.trans_eq x.property.symm)
  have hV (s : Time.Domain.closedInterval hT) (hs : s.val ∈ Icc r T) :
      ContMDiff S₃ 𝓘(ℝ,EuclideanSpace ℝ ι) ∞ (V ∘ inclusion _ t s) := by
    have hd : ContMDiff S₃ 𝓘(ℝ,ι → ℝ) ∞ fun x i => U i (inclusion _ t s x) :=
      contMDiff_pi_space.mpr (hc s hs.1)
    exact (EuclideanSpace.equiv ι ℝ).symm.contDiff.contMDiff.comp hd
  have key := (h σ).array_face θ e hs v hr.2 (EuclideanSpace.basisFun (Fin 3) ℝ) h₁ h₂ hV
  have hn (p : ℝ≥0∞) : eLpNorm (fun p => DivCurl.arrayNorm fun i => U i p) p
      (F.faceMeasure σ θ v) = eLpNorm V p ((h σ).nullSlab θ e hs v hr.2).nullMeasure := by
    rw [← P.pair_measure h hr σ θ e v hs]
    refine eLpNorm_congr_norm_ae (.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (Real.sqrt_nonneg _)).trans (DivCurl.arrayNorm_eq _)
  have hb (q : ℝ≥0∞) : (⨆ s : Icc r T,
      (eLpNorm (V ∘ inclusion (Time.Domain.closedInterval hT) t ⟨s,hs s.2⟩) 2
          ((h σ).sliceVolume (EuclideanSpace.basisFun (Fin 3) ℝ) ⟨s,hs s.2⟩) +
        eLpNorm (arrayRate ((h σ).slab.slice_metric ⟨s,hs s.2⟩)
          (V ∘ inclusion (Time.Domain.closedInterval hT) t ⟨s,hs s.2⟩)) q
          ((h σ).sliceVolume (EuclideanSpace.basisFun (Fin 3) ℝ) ⟨s,hs s.2⟩))) ≤
        F.stripSize σ q U := by
    refine iSup_le fun s => le_iSup₂_of_le ⟨s.val,hs s.2⟩ s.2.1 (le_of_eq ?_)
    have h₀ := P.array_sizes h σ (s := ⟨s.val,hs s.2⟩) (hc _ s.2.1) q
    exact congrArg₂ (· + ·) h₀.1 h₀.2
  refine ⟨?_,fun p hp => ?_⟩
  · rw [hn]
    exact key.1.trans (mul_le_mul_right (hb _) _)
  · rw [hn]
    exact (key.2 p hp.1 hp.2).trans (mul_le_mul_right (hb _) _)

end Arrays

/-- (P1)–(P4) for a pair of fixed phases on `[0,T]` with the common birth `r < T`. -/
theorem pair_bounds (h₁ : GradientConstant S₁) (h₂ : HalfConstant S₂) {C : ℝ} (hC : 1 ≤ C)
    (hK : K ≤ C) (ht : traceConstant S₁ S₂ K ≤ C)
    (hd : ∀ (σ : Sign) (θ : Sphere) (v : ℝ),
      let H := (P.pair (fun σ => (h σ).phase) ⟨hr.1,hr.2.le⟩).face (γ := σ) θ hr.2 v
      eLpNorm (H.face.derivativeLength H.face.L) 3 H.face.faceMeasure +
        eLpNorm (H.face.derivativeLength H.face.Nfield) 3 H.face.faceMeasure ≤
          ENNReal.ofReal C) :
    (P.pair (fun σ => (h σ).phase) ⟨hr.1,hr.2.le⟩).Bounds C := by
  haveI := leaf_countable (J := Time.Domain.closedInterval hT) (t := t)
  have he (θ : Sphere) : Nonempty (OrthonormalBasis (Fin 2) ℝ (planeAt θ)) :=
    ⟨(stdOrthonormalBasis ℝ (planeAt θ)).reindex (finCongr (Angular.planeAt_finrank θ))⟩
  have ht' : ENNReal.ofReal (traceConstant S₁ S₂ K) ≤ ENNReal.ofReal C :=
    ENNReal.ofReal_le_ofReal ht
  have hp (σ : Sign) (θ : Sphere) (v : ℝ) := P.pair_range (fun σ => (h σ).phase) hr σ θ v
  refine
    { one_le := hC
      slope_le := fun σ θ p _ => ?_
      regular := fun σ θ hb v => ?_
      face_two := fun σ θ v ι _ U hU => ?_
      face_power := fun σ θ v ι _ U hU p hq => ?_
      birth_trace := fun σ θ hb v f hf h₃ h₄ => ?_
      singleton_trace := fun σ θ hb => absurd hb hr.2.ne }
  · have h₀ : 0 < K := zero_lt_one.trans_le (h σ).one_le
    have hb := (h σ).null_lapse p θ
    have := inv_anti₀ (inv_pos.mpr h₀) hb.1
    rw [inv_inv] at this
    exact this.trans hK
  · obtain ⟨e⟩ := he θ
    exact Atoms.Face.weak_condition (h σ) _ θ e (hp σ θ v) S₁ S₂ hC ht (hd σ θ v)
  · obtain ⟨e⟩ := he θ
    exact (P.pair_array h hr σ θ e v h₁ h₂ hU).1.trans (mul_le_mul_left ht' _)
  · obtain ⟨e⟩ := he θ
    exact ((P.pair_array h hr σ θ e v h₁ h₂ hU).2 p hq).trans (mul_le_mul_left ht' _)
  · obtain ⟨e⟩ := he θ
    obtain ⟨a,ha,hb'⟩ := Atoms.Face.half_finite _ (h σ) θ e (hp σ θ v) S₁ S₂ hf h₃.2 h₄.2
    exact ⟨a,ha,hb'.trans (mul_le_mul_left ht' _)⟩

end Strategy.PhaseSlab
end Curvature
