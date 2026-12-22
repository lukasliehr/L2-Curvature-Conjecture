import Curvature.Optical.Negative.Frame
import Curvature.Geometry.AlongMap
import Curvature.Optical.SectionCurl

/-!
# An interior chart for arbitrary normal optical data

The open case of `st:fm113-1:transported-connection` uses only the
original data on their open domain. The fields live in the tangent
spaces of the product along the map H. The connection is the
spacetime derivative along H, followed by the actual screen projection.
-/

open Filter Set Module Manifold IsManifold TopologicalSpace Bundle
open scoped ContDiff Manifold Topology
noncomputable section

namespace Curvature.Optical.Transported

open Sharp (X)
open NormalFoliation
open AlongMap

private theorem mixed_smooth {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {F : P → E} {x : P}
    (h : ContDiffAt ℝ ∞ F x) (v w : P) : MixedAt v w F x := by
  have hc := h.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have he (v w : P) : RegularAt v (part w F) x := by
    have hh : ContDiffAt ℝ 1 (fderiv ℝ F) x :=
      h.fderiv_right (by convert! ENat.natCast_le_of_coe_top_le_withTop le_rfl 2 using 1)
    refine (of_contDiffAt v (hh.clm_apply (contDiffAt_const (c := w)))).congr ?_
    exact (hc.eventually (by simp)).mono fun _ hy => (hy.differentiableAt (by simp)).lineDeriv_eq_fderiv
  exact ⟨of_contDiffAt v hc,of_contDiffAt w hc,he v w,he w v⟩

private theorem D_germ {P E N : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ,E) ∞ N]
    {H : P → N} {g : BilinearField 𝓘(ℝ,E) N} (hg : SmoothMetric 𝓘(ℝ,E) g)
    {Y Z : AlongMap.Field E H} {p : P} (he : ∀ᶠ q in 𝓝 p, Y q = Z q) (v : P) :
    AlongMap.D hg v Y p = AlongMap.D hg v Z p := by
  let ρ := chartAt E (H p)
  have hc : AlongMap.coords ρ Y =ᶠ[𝓝 p] AlongMap.coords ρ Z :=
    he.mono fun _ hy => congrArg _ hy
  dsimp only [AlongMap.D,coordinateD]
  rw [(part_germ v hc).eq_of_nhds,hc.eq_of_nhds]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    {I : Opens ℝ} {a : Data (E := E) I M} {O : Set (I × M)}

local notation "A" => 𝓘(ℝ,ℝ × E)
local notation "J" => 𝓘(ℝ,ℝ × X)

structure OpenFace (f : Negative a O) (W : Set (ℝ × X)) (H : ℝ × X → I × M) (u : ℝ) : Prop where
  isOpen : IsOpen W
  maps : MapsTo H W O
  smooth : ContMDiffOn J A ∞ H W
  immersion : ∀ z ∈ W, Function.Injective (mfderiv J A H z)
  time : ∀ z ∈ W, (H z).1.val = z.1
  level : ∀ z ∈ W, f.U (H z) = u
  transported : ∀ z ∈ W, velocity (ℝ × E) H (1,0) z = a.lapseValue (H z) • f.L (H z)

namespace OpenFace

variable {f : Negative a O} {W : Set (ℝ × X)} {H : ℝ × X → I × M}
    {u : ℝ} (P : OpenFace f W H u) {z : ℝ × X}

def Z (_P : OpenFace f W H u) (z : ℝ × X) : X →L[ℝ] TangentSpace A (H z) :=
  (mfderiv J A H z).comp (spaceL X)

def γ (z : ℝ × X) : Chart.Form X := pullForm (P.Z z) (a.metric (H z))

def K (z : ℝ × X) (v w : X) :=
  a.lapseValue (H z) * a.metric (H z)
    (a.smooth.vectorDerivative f.L (H z) (P.Z z v)) (P.Z z w)

def derivativeZ (z : ℝ × X) (v : X) :=
  AlongMap.D a.smooth (1,0) (H := H) (fun y => P.Z y v) z

theorem mem (hz : z ∈ W) (v : X) : P.Z z v ∈ (f.screen.fibre (H z)).plane := by
  have hd := (P.smooth.contMDiffAt (P.isOpen.mem_nhds hz)).mdifferentiableAt (by simp)
  have he {k : I × M → ℝ} {r : ℝ × X → ℝ} (hk : MDifferentiableAt A 𝓘(ℝ,ℝ) k (H z))
      (h : ∀ y ∈ W, k (H y) = r y) :
      mvfderiv A k (H z) (P.Z z v) = fderiv ℝ r z (0,v) := by
    have he : k ∘ H =ᶠ[𝓝 z] r := (P.isOpen.eventually_mem hz).mono fun y hy => h y hy
    rw [← he.fderiv_eq (𝕜 := ℝ),← mfderiv_eq_fderiv,mfderiv_comp _ hk hd]
    rfl
  rw [f.screen_iff (P.maps hz)]
  constructor
  · rw [he (Phase.smooth_clock.mdifferentiable (by simp) _) P.time,fderiv_fst]
    rfl
  · have hh : MDifferentiableAt A 𝓘(ℝ,ℝ) f.U (H z) :=
      (f.smooth.contMDiffAt (f.isOpen.mem_nhds (P.maps hz))).mdifferentiableAt (by simp)
    rw [he (r := fun _ => u) hh P.level,fderiv_const_apply,zero_apply]

theorem injective (hz : z ∈ W) : Function.Injective (P.Z z) :=
  fun _ _ he => congrArg Prod.snd (P.immersion z hz he)

theorem K_eq (hz : z ∈ W) (v w : X) :
    letI := tangent_finite A (H z)
    P.K z v w = a.lapseValue (H z) * bilinear (f.chi (H z)) (P.Z z v) (P.Z z w) := by
  letI := tangent_finite A (H z)
  rw [K,f.phase.chi_apply,Screen.proj_eq _ (P.mem hz v),Screen.proj_eq _ (P.mem hz w)]

theorem K_symm (hz : z ∈ W) (v w : X) : P.K z v w = P.K z w v := by
  letI := tangent_finite A (H z)
  rw [P.K_eq hz,P.K_eq hz]
  exact congrArg (a.lapseValue (H z) * ·)
    (f.phase.chi_symm (P.maps hz) ⟨_,P.mem hz v⟩ ⟨_,P.mem hz w⟩)

include P in
theorem mixed (v w : ℝ × X) : MixedMap (ℝ × E) W v w H := by
  intro χ hχ y hy hy'
  exact mixed_smooth (contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_of_mem_maximalAtlas hχ hy').comp y
      (P.smooth.contMDiffAt (P.isOpen.mem_nhds hy)))) _ _

theorem derivativeZ_eq (hz : z ∈ W) (v : X) :
    P.derivativeZ z v =
      mvfderiv A a.lapseValue (H z) (P.Z z v) • f.L (H z) +
        a.lapseValue (H z) • a.smooth.vectorDerivative f.L (H z) (P.Z z v) := by
  have hs := P.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have hL := f.phase.smooth_L.contMDiffAt (f.isOpen.mem_nhds (P.maps hz))
  have hn := a.lapse_smooth (H z)
  have ht := AlongMap.torsion a.smooth P.isOpen hs (P.mixed (1,0) (0,v)) hz
  have he : ∀ᶠ y in 𝓝 z, velocity (ℝ × E) H (1,0) y = (a.lapseValue • f.L) (H y) :=
    (P.isOpen.eventually_mem hz).mono fun _ hy => P.transported _ hy
  have eq := D_germ a.smooth (H := H) (Y := velocity (ℝ × E) H (1,0))
    (Z := fun y => (a.lapseValue • f.L) (H y)) he (0,v)
  have hh := D_pullback a.smooth (hs.contMDiffAt (P.isOpen.mem_nhds hz))
    (Y := a.lapseValue • f.L) ((hn.smul_section hL).of_le (by simp)) (0,v)
  refine ht.trans (eq.trans (hh.trans ?_))
  classical
  let V : TangentField (ℝ × E) (I × M) := fun y =>
    if h : y = H z then h.symm ▸ P.Z z v else 0
  have hv : V (H z) = P.Z z v := by simp [V]
  have hc := a.smooth.cov_leibniz V (hL.mdifferentiableAt (by simp))
    (hn.mdifferentiableAt (by simp))
  rw [SmoothMetric.cov,act,SmoothMetric.cov,hv] at hc
  exact hc

theorem derivativeZ_pair (hz : z ∈ W) (v w : X) :
    a.metric (H z) (P.derivativeZ z v) (P.Z z w) = P.K z v w := by
  have h : a.metric (H z) (f.L (H z)) (P.Z z w) = 0 := f.L_screen ⟨_,P.mem hz w⟩
  rw [P.derivativeZ_eq hz,map_add,add_apply,map_smul,smul_apply,h,smul_zero,zero_add,
    map_smul,smul_apply,smul_eq_mul]
  rfl

theorem metric_derivative (hz : z ∈ W) (v w : X) :
    HasLineDerivAt ℝ (fun y => P.γ y v w) (2 * P.K z v w) z (1,0) := by
  have hs := P.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)
  have hd (v : X) := velocity_regular P.isOpen hs (P.mixed (1,0) (0,v))
  have hh : HasLineDerivAt ℝ (fun y => P.γ y v w)
      (a.metric (H z) (P.derivativeZ z v) (P.Z z w) +
       a.metric (H z) (P.Z z v) (P.derivativeZ z w)) z (1,0) :=
    AlongMap.metric_pairing a.smooth P.isOpen hs (hd v) (hd w) hz
  rwa [a.metric_symm (H z) (P.Z z v),P.derivativeZ_pair hz,P.derivativeZ_pair hz,
    P.K_symm hz w v,← two_mul] at hh

end OpenFace
end Curvature.Optical.Transported
