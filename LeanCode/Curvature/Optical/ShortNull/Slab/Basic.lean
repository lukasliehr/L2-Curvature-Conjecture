import Curvature.Optical.ClosedData.Germs
import Curvature.Optical.ShortNull.Ambient
import Curvature.Optical.ShortNull.Surface.Basic

/-!
# Short null slabs with a transported chart

Definition `st:short-null:setting` (1). The chart is a smooth embedding of the closed strip
`[t₀,t₁] × ℝ²` onto the hypersurface, with local smooth extensions at the caps, along whose
first coordinate the clock increases with unit speed and the velocity is `nL`. The field L is
normal to the hypersurface. That L is null, normalized by `g(L,T) = -1` and future, that the
chart is an immersion and that `TH = L^⊥` are consequences. L is unique with these properties.
-/

open Filter Set Manifold Module
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.ShortNull
open Heat.Plane (X)

/-- The closed strip `[t₀,t₁] × ℝ²`. -/
abbrev Strip (t₀ t₁ : ℝ) : Set (ℝ × X) := ClosedData.cylinder t₀ t₁ X

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]

local notation "𝓒" => 𝓘(ℝ,ℝ × X)
local notation "𝓟" => 𝓘(ℝ,X)

/-- A short null slab over `[t₀,t₁]` with a transported chart of constant `C`. The values of
the field `L` matter only on the hypersurface `carrier`, those of `Ψ` only on the strip. -/
structure Slab (I : ModelWithCorners ℝ E H) [IsManifold I ∞ M] (g : BilinearField I M)
    (t : M → ℝ) (t₀ t₁ C : ℝ) where
  ambient : Ambient I g t
  lt : t₀ < t₁
  short : t₁ - t₀ ≤ 1
  lapse_le : ∀ p, t p ∈ Icc t₀ t₁ → lapse I g t p ≤ 1
  one_le : 1 ≤ C
  carrier : Set M
  L : ∀ p : M, TangentSpace I p
  Ψ : ℝ × X → M
  embedding : Topology.IsEmbedding ((Strip t₀ t₁).restrict Ψ)
  image : Ψ '' Strip t₀ t₁ = carrier
  extension : ∀ z ∈ Strip t₀ t₁, ∀ a, Ψ z ∈ (extChartAt I a).source →
    Coarea.ExtendsAt ∞ (Strip t₀ t₁) z (extChartAt I a ∘ Ψ)
  over_time : ∀ z ∈ Strip t₀ t₁, t (Ψ z) = z.1
  velocity : ∀ z ∈ Strip t₀ t₁, mfderivWithin 𝓒 I Ψ (Strip t₀ t₁) z ((1,0) : ℝ × X) =
    lapse I g t (Ψ z) • L (Ψ z)
  orthogonal : ∀ z ∈ Strip t₀ t₁, ∀ v : ℝ × X,
    g (Ψ z) (L (Ψ z)) (mfderivWithin 𝓒 I Ψ (Strip t₀ t₁) z v) = 0
  bounds : ∀ z ∈ Strip t₀ t₁, ∀ v : X,
    C⁻¹ * ‖v‖^2 ≤ g (Ψ z) (mfderivWithin 𝓒 I Ψ (Strip t₀ t₁) z ((0,v) : ℝ × X))
        (mfderivWithin 𝓒 I Ψ (Strip t₀ t₁) z ((0,v) : ℝ × X)) ∧
      g (Ψ z) (mfderivWithin 𝓒 I Ψ (Strip t₀ t₁) z ((0,v) : ℝ × X))
        (mfderivWithin 𝓒 I Ψ (Strip t₀ t₁) z ((0,v) : ℝ × X)) ≤ C * ‖v‖^2

namespace Slab

variable {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] {g : BilinearField I M} {t : M → ℝ}
    {t₀ t₁ C : ℝ} (S : Slab I g t t₀ t₁ C) {z : ℝ × X} {p : M}

local notation "D" => Strip t₀ t₁

/-- The differential of the chart, taken within the closed strip. -/
def push (z : ℝ × X) : ℝ × X →L[ℝ] TangentSpace I (S.Ψ z) :=
  mfderivWithin 𝓒 I S.Ψ (Strip t₀ t₁) z

/-- The coordinate field `Z_i = ∂_{y_i}Ψ` in the direction `v`. -/
def lift (z : ℝ × X) : X →L[ℝ] TangentSpace I (S.Ψ z) :=
  (S.push z).comp (ContinuousLinearMap.inr ℝ ℝ X)

theorem lift_apply (v : X) : S.lift z v = S.push z (0,v) := rfl

/-- The spatial normal `N = L - T`. -/
def N (p : M) : TangentSpace I p := S.L p - normal I g t p

include S in
theorem unique : UniqueDiffOn ℝ (Strip t₀ t₁) := ClosedData.unique S.lt

theorem mem (hz : z ∈ D) : S.Ψ z ∈ S.carrier := S.image.subset (mem_image_of_mem _ hz)

theorem exists_chart (hp : p ∈ S.carrier) : ∃ z ∈ D, S.Ψ z = p := S.image.superset hp

theorem injOn : InjOn S.Ψ D := injOn_iff_injective.mpr S.embedding.injective

theorem time_mem (hp : p ∈ S.carrier) : t p ∈ Icc t₀ t₁ := by
  obtain ⟨z,hz,rfl⟩ := S.exists_chart hp
  rw [S.over_time z hz]
  exact hz.1

theorem smooth : ContMDiffOn 𝓒 I ∞ S.Ψ D := fun z hz =>
  contMDiffWithinAt_iff_target.mpr
    ⟨(continuousOn_iff_continuous_restrict.mpr S.embedding.continuous) z hz,
      ((S.extension z hz (S.Ψ z) (mem_extChartAt_source _)).regular hz).contMDiffWithinAt⟩

theorem push_time (hz : z ∈ D) (v : ℝ × X) : mvfderiv I t (S.Ψ z) (S.push z v) = v.1 := by
  have hd : UniqueDiffWithinAt ℝ D z := S.unique z hz
  have he : EqOn (t ∘ S.Ψ) Prod.fst D := fun y h => S.over_time y h
  have hh := mfderiv_comp_mfderivWithin z (S.ambient.clock.mdifferentiable _)
    ((S.smooth z hz).mdifferentiableWithinAt (by simp)) hd.uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,fderivWithin_congr he (he hz),
    hasFDerivAt_fst.hasFDerivWithinAt.fderivWithin hd] at hh
  exact (DFunLike.congr_fun hh v).symm

theorem push_axis (hz : z ∈ D) : S.push z (1,0) = lapse I g t (S.Ψ z) • S.L (S.Ψ z) :=
  S.velocity z hz

theorem push_apply (hz : z ∈ D) (v : ℝ × X) :
    S.push z v = (v.1 * lapse I g t (S.Ψ z)) • S.L (S.Ψ z) + S.lift z v.2 := by
  rw [mul_smul,← S.push_axis hz,lift_apply,← map_smul,← map_add]
  congr 1
  ext <;> simp

include S in
theorem lapse_pos (p : M) : 0 < lapse I g t p := S.ambient.lapse_pos p

/-- The normal L is null. -/
theorem null (hp : p ∈ S.carrier) : g p (S.L p) (S.L p) = 0 := by
  obtain ⟨z,hz,rfl⟩ := S.exists_chart hp
  have h := S.orthogonal z hz (1,0)
  rw [S.velocity z hz,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (S.lapse_pos _).ne'

/-- The normalization `g(L,T) = -1`, from the unit speed of the clock. -/
theorem normalized (hp : p ∈ S.carrier) : g p (S.L p) (normal I g t p) = -1 := by
  obtain ⟨z,hz,rfl⟩ := S.exists_chart hp
  have h := S.push_time hz (1,0)
  rw [S.push_axis hz,map_smul,smul_eq_mul] at h
  rw [S.ambient.metric.symm,S.ambient.flat,h]

/-- L is future causal in the time orientation of T. -/
theorem future (hp : p ∈ S.carrier) : Bel.FutureCausal S.ambient.orientation (S.L p) :=
  S.ambient.null_future p (S.null hp) (S.normalized hp)

theorem immersion (hz : z ∈ D) : Function.Injective (S.push z) := by
  intro u v h
  by_contra hne
  have h₀ : S.push z (u - v) = 0 := by rw [map_sub,h,sub_self]
  have h₁ : (u - v).1 = 0 := by rw [← S.push_time hz,h₀,map_zero]
  have h₂ : u - v = (0,(u - v).2) := Prod.ext h₁ rfl
  have hb := (S.bounds z hz (u - v).2).1
  rw [← h₂,show mfderivWithin 𝓒 I S.Ψ D z (u - v) = 0 from h₀,map_zero] at hb
  have hC := inv_pos.mpr (zero_lt_one.trans_le S.one_le)
  have hn : ‖(u - v).2‖ = 0 := by
    have h := nonpos_of_mul_nonpos_right hb hC
    exact pow_eq_zero_iff two_ne_zero |>.mp (h.antisymm (sq_nonneg _))
  exact hne (sub_eq_zero.mp (h₂.trans (Prod.ext rfl (norm_eq_zero.mp hn))))

/-- The tangent space of the null hypersurface is `L^⊥`. -/
theorem tangent (hz : z ∈ D) : LinearMap.range (S.push z).toLinearMap =
    LinearMap.ker (g (S.Ψ z) (S.L (S.Ψ z))).toLinearMap := by
  letI := tangent_finite I (S.Ψ z)
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v,rfl⟩
    exact S.orthogonal z hz v
  · have hn : (g (S.Ψ z) (S.L (S.Ψ z))).toLinearMap ≠ 0 := fun h => by
      have := S.normalized (S.mem hz)
      rw [show g (S.Ψ z) (S.L (S.Ψ z)) (normal I g t (S.Ψ z)) = 0 from
        LinearMap.congr_fun h _] at this
      exact absurd this (by simp)
    have h₁ := LinearMap.finrank_range_of_inj (f := (S.push z).toLinearMap) (S.immersion hz)
    have h₂ := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    have h₃ : finrank ℝ (TangentSpace I (S.Ψ z)) = 4 := S.ambient.dim
    rw [finrank_prod,finrank_self,finrank_euclideanSpace_fin] at h₁
    omega

/-- T is transverse to the null hypersurface. -/
theorem transverse (hz : z ∈ D) (v : ℝ × X) : S.push z v ≠ normal I g t (S.Ψ z) := by
  intro h
  have h₁ := S.orthogonal z hz v
  rw [show mfderivWithin 𝓒 I S.Ψ D z v = _ from h,S.normalized (S.mem hz)] at h₁
  exact absurd h₁ (by simp)

/-- Every vector is tangent to the hypersurface up to a multiple of T. -/
theorem exists_split (hz : z ∈ D) (x : TangentSpace I (S.Ψ z)) : ∃ v : ℝ × X,
    x = S.push z v - g (S.Ψ z) (S.L (S.Ψ z)) x • normal I g t (S.Ψ z) := by
  have h : x + g (S.Ψ z) (S.L (S.Ψ z)) x • normal I g t (S.Ψ z) ∈
      LinearMap.range (S.push z).toLinearMap := by
    rw [S.tangent hz,LinearMap.mem_ker]
    change g (S.Ψ z) (S.L (S.Ψ z)) (x + _) = 0
    rw [map_add,map_smul,S.normalized (S.mem hz),smul_eq_mul,mul_neg_one,add_neg_cancel]
  obtain ⟨v,hv⟩ := h
  exact ⟨v,eq_sub_of_add_eq hv.symm⟩

/-- L is the only normal field of the hypersurface with `g(L,T) = -1`. -/
theorem normal_unique (hz : z ∈ D) {W : TangentSpace I (S.Ψ z)}
    (h : ∀ v, g (S.Ψ z) W (S.push z v) = 0) (hT : g (S.Ψ z) W (normal I g t (S.Ψ z)) = -1) :
    W = S.L (S.Ψ z) := by
  rw [← sub_eq_zero]
  apply S.ambient.metric.nondegenerate (S.Ψ z)
  ext x
  obtain ⟨v,hv⟩ := S.exists_split hz x
  have h₁ : g (S.Ψ z) (S.L (S.Ψ z)) (S.push z v) = 0 := S.orthogonal z hz v
  rw [map_zero,hv]
  simp only [map_sub,map_smul,sub_apply,smul_eq_mul,h,h₁,hT,S.normalized (S.mem hz)]
  simp

section Spatial

theorem N_perp_T (hp : p ∈ S.carrier) : g p (normal I g t p) (S.N p) = 0 := by
  rw [N,map_sub,S.ambient.unit,S.ambient.metric.symm,S.normalized hp,sub_self]

/-- `N` is tangent to the leaf. -/
theorem N_spatial (hp : p ∈ S.carrier) : mvfderiv I t p (S.N p) = 0 :=
  (S.ambient.spatial_iff p _).mp (S.N_perp_T hp)

theorem N_unit (hp : p ∈ S.carrier) : g p (S.N p) (S.N p) = 1 := by
  have h := S.ambient.metric.symm p (normal I g t p) (S.L p)
  simp only [N,map_sub,sub_apply,S.null hp,h,S.normalized hp,S.ambient.unit]
  norm_num

/-- The coordinate fields `Z_i` of a section are tangent to the leaf. -/
theorem lift_spatial (hz : z ∈ D) (v : X) : mvfderiv I t (S.Ψ z) (S.lift z v) = 0 :=
  S.push_time hz (0,v)

theorem lift_perp_T (hz : z ∈ D) (v : X) :
    g (S.Ψ z) (normal I g t (S.Ψ z)) (S.lift z v) = 0 :=
  (S.ambient.spatial_iff _ _).mpr (S.lift_spatial hz v)

/-- `N` is perpendicular to the section. -/
theorem N_perp (hz : z ∈ D) (v : X) : g (S.Ψ z) (S.N (S.Ψ z)) (S.lift z v) = 0 := by
  have h₁ : g (S.Ψ z) (S.L (S.Ψ z)) (S.lift z v) = 0 := S.orthogonal z hz (0,v)
  rw [N,map_sub,sub_apply,h₁,S.lift_perp_T hz,sub_self]

end Spatial
end Slab
end Curvature.Optical.ShortNull
