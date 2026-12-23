import Curvature.Connection.Setting.Slab
import Curvature.Registration.SignedReference.Development
import Curvature.Restart.GraphSlab.Levels

/-!
# The signed clock of an export

For definition `st:fd180-6:export`. The sign `q = ±1` is `UnitTime.sign b`, with `b = true` for the
terminal side `J_q = [-1,0]` and `b = false` for `J_q = [0,1]`. The change of the product
coordinates is `F_q(s,x) = (qs,x)` and the new clock is `τ = qt`. A maximal slab stays a maximal
slab under every change of the clock of slope `±1`: the spacetime, its metric and the full leaves
with their inclusions are kept, the lapse is unchanged and the future normal is multiplied by the
slope. The Cauchy test uses the new clock minus the lower end of the new interval.
-/

open Filter MeasureTheory Module Set IsManifold Manifold
open scoped ENNReal ContDiff Manifold Topology
noncomputable section

namespace Curvature.LowReference.Export

open Harmonic (X)
open Registration (Change)
open Registration.UnitTime (domain left right sign)
open Restart.GraphSlab (interval)
open Temporal (Leaf inclusion)

local notation "A₄" => 𝓡∂ 4
local notation "S₃" => 𝓘(ℝ,X)

section Sign

variable (b : Bool)

theorem sign_cases : sign b = 1 ∨ sign b = -1 := by cases b <;> simp [sign]

theorem sign_square : sign b * sign b = 1 := by cases b <;> norm_num [sign]

theorem sign_cancel (s : ℝ) : sign b * (sign b * s) = s := by
  rw [← mul_assoc,sign_square,one_mul]

/-- The map `s ↦ qs` of the time axis. It is its own inverse. -/
def scale : ℝ ≃ₜ ℝ where
  toFun s := sign b * s
  invFun s := sign b * s
  left_inv := sign_cancel b
  right_inv := sign_cancel b
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

theorem scale_derivative (s : ℝ) : HasDerivAt (scale b) (sign b) s := by
  have h := (hasDerivAt_id' s).const_mul (sign b)
  rw [mul_one] at h
  exact h

/-- The interval `J_q = q[0,1]`. -/
theorem domain_iff (s : ℝ) : s ∈ (domain b).carrier ↔ sign b * s ∈ Icc (0:ℝ) 1 := by
  change s ∈ Icc (left b) (right b) ↔ _
  cases b
  · simp [left,right,sign]
  · simp only [left,right,sign,if_true,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

/-- The change from the clock on `[0,1]` to the clock `τ = qs` on `J_q`. -/
def exchange (h : (0:ℝ) < 1) : Change (interval h).toDomain (domain b) where
  e := scale b
  slope := sign b
  sign := sign_cases b
  mem s := by
    rw [domain_iff]
    change s ∈ Icc (0:ℝ) 1 ↔ sign b * (sign b * s) ∈ Icc (0:ℝ) 1
    rw [sign_cancel]
  smooth := contDiff_const.mul contDiff_id
  derivative := scale_derivative b
  inverse := scale_derivative b

/-- The change of product coordinates `F_q(s,x) = (qs,x)`. -/
def coordinates : ℝ × X ≃ₜ ℝ × X := (scale b).prodCongr (Homeomorph.refl X)

/-- `F_q` is smooth, maps `[0,1] × ℝ³` onto `J_q × ℝ³` and is its own inverse. -/
theorem coordinates_properties :
    (∀ s x, coordinates b (s,x) = (sign b * s,x)) ∧ (coordinates b).symm = coordinates b ∧
      ContDiff ℝ ∞ (coordinates b) ∧
      coordinates b '' (Icc (0:ℝ) 1 ×ˢ univ) = (domain b).carrier ×ˢ univ := by
  refine ⟨fun _ _ => rfl,rfl,(contDiff_const.mul contDiff_fst).prodMk contDiff_snd,?_⟩
  ext ⟨s,x⟩
  rw [mem_prod,domain_iff]
  constructor
  · rintro ⟨⟨r,y⟩,⟨hr,-⟩,he⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨(sign_cancel b r).symm ▸ hr,mem_univ _⟩
  · exact fun h => ⟨(sign b * s,x),⟨h.1,mem_univ _⟩,Prod.ext (sign_cancel b s) rfl⟩

end Sign

section Slab

theorem trace_opposite {N : Type*} [TopologicalSpace N] [ChartedSpace X N]
    [IsManifold 𝓘(ℝ,X) ∞ N] {h : BilinearField 𝓘(ℝ,X) N} (hh : IsRiemannian 𝓘(ℝ,X) h)
    (K : BilinearField 𝓘(ℝ,X) N) (p : N) :
    Initial.trace hh (-K) p = -Initial.trace hh K p := by
  obtain ⟨b,-⟩ := hh.exists_ortho p
  rw [Initial.trace_components _ _ b,Initial.trace_components _ _ b]
  simp only [Pi.neg_apply,neg_apply,mul_neg,Finset.sum_neg_distrib]

/-- A constant sign of the normal multiplies the second form. -/
theorem second_sign {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace X N] {I : ModelWithCorners ℝ E H} [IsManifold I 1 M]
    {g : BilinearField I M} (hg : SmoothMetric I g) {r : ℝ} (hr : r = 1 ∨ r = -1) (j : N → M)
    (Y : ∀ x : N, TangentSpace I (j x)) :
    Hypersurface.secondForm 𝓘(ℝ,X) I hg j (fun x => r • Y x) =
      r • Hypersurface.secondForm 𝓘(ℝ,X) I hg j Y := by
  rcases hr with rfl | rfl
  · simp only [one_smul]
  · simp only [neg_one_smul]
    exact (Registration.Reversal.second_neg hg j Y).trans (funext fun x =>
      (neg_one_smul ℝ (Hypersurface.secondForm 𝓘(ℝ,X) I hg j Y x)).symm)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
    [IsManifold (𝓡∂ 4) ∞ M] {g : BilinearField (𝓡∂ 4) M} {J K : Time.Domain} {t : M → ℝ}
    {a b a' b' : ℝ} {o : DivCurl.TimeOrientation (𝓡∂ 4) g}
    [∀ s : J, ChartedSpace X (Leaf J t s)] [∀ s : J, IsManifold 𝓘(ℝ,X) ∞ (Leaf J t s)]
    (h : MaximalSlab g J t a b o) (c : Change J K)

include h in
/-- The fields of a leaf do not depend on the sign of the clock. -/
theorem changed_level {L : M → Prop} [ChartedSpace X (Subtype L)]
    [IsManifold 𝓘(ℝ,X) ∞ (Subtype L)] (H : MaximalSlab.Level h.metric t L) :
    MaximalSlab.Level h.metric (c.clock t) L := by
  have hc := h.space.slab.clock
  refine ⟨H.smooth,H.spatial,H.complete,fun p => ?_,fun ε hε => ?_⟩
  · have hn : (fun q : Subtype L => normal A₄ g (c.clock t) q.val) =
        fun q => c.slope • normal A₄ g t q.val := funext fun q => c.normal_eq hc q.val
    rw [hn]
    rcases c.sign with hs | hs
    · simp only [hs,one_smul]
      exact H.maximal p
    · simp only [hs,neg_one_smul]
      rw [Registration.Reversal.second_neg h.metric.toSmoothMetric
        (Subtype.val : Subtype L → M) (fun q : Subtype L => normal A₄ g t q.val),trace_opposite,
        H.maximal p,neg_zero]
  · obtain ⟨Q,hQ,hq⟩ := H.normalized ε hε
    exact ⟨Q,hQ,fun q hq' => by rw [c.lapse_eq hc]; exact hq q hq'⟩

variable [T2Space M]

/-- A maximal slab is a maximal slab in every clock of slope `±1`, over the new interval and with
the time orientation of the new clock. The leaves keep their charts. -/
theorem changed (hi : K.carrier = Icc a' b') :
    letI := c.charts (t := t)
    letI := c.manifold (t := t)
    MaximalSlab g K (c.clock t) a' b' (c.space h.space).slab.orientation := by
  letI := c.charts (t := t)
  letI := c.manifold (t := t)
  have hc := h.space.slab.clock
  obtain ⟨s₀,hs₀,-⟩ := J.proper
  have P := c.param hc (h.parametrization ⟨s₀,hs₀⟩)
  exact {
    interval := hi
    atlas := h.atlas
    metric := h.metric
    vacuum := h.vacuum
    clock := c.smooth_clock h.clock
    onto := (c.space h.space).onto
    timelike := (c.space h.space).slab.timelike
    past := (c.space h.space).slab.negative_gradient_future
    level := fun s => MaximalSlab.transferLevel (c.predicate t s)
      (changed_level h c (h.level (c.index.symm s)))
    cauchy := fun s D γ hγ => by
      simpa only [sub_left_inj] using c.cauchy hc (fun s hs => h.cauchy_time s hs) s s.property
        D γ hγ
    curve := fun p => by
      obtain ⟨γ,hp,_,hγ,hv⟩ := P.normal_line p
      exact ⟨γ,hp,hγ,hv⟩ }

omit [T2Space M] in
/-- The vector v is future for the new clock if and only if the multiple of v by the slope is future
for the old one. In particular the slope times the old normal is future. -/
theorem changed_future (p : M) (v : TangentSpace A₄ p) :
    letI := c.charts (t := t)
    letI := c.manifold (t := t)
    (c.space h.space).slab.orientation.future p v ↔ o.future p (c.slope • v) := by
  letI := c.charts (t := t)
  letI := c.manifold (t := t)
  have ho : o.future p (c.slope • v) ↔ h.space.slab.orientation.future p (c.slope • v) :=
    iff_of_eq (congrArg (fun o => o.future p (c.slope • v)) h.orientation_eq.symm)
  rw [ho,(c.space h.space).slab.future_iff_dt_pos,h.space.slab.future_iff_dt_pos,
    c.d_clock h.space.slab.clock]
  rcases c.sign with hs | hs
  · rw [hs,one_smul,one_smul]
  · rw [hs,neg_one_smul,neg_one_smul,map_neg,neg_apply,Timelike,Timelike,map_neg (g p),
      neg_apply,map_neg,neg_neg]

end Slab

end Curvature.LowReference.Export
