import Curvature.Extension.Classical.Interior.Kernels.Near
import Curvature.Extension.Classical.Interior.Kernels.Far

/-!
# Kernel bounds for the interior shell argument

For `st:classical-extension:annulus-higher` the local bound uses a
single constant `kernel_near` at every derivative order after the
derivatives have been moved onto the source. The separated estimate
`kernel_far` instead differentiates smooth regularizations of the
homogeneous kernels and costs the indicated power of the shell gap.
-/
