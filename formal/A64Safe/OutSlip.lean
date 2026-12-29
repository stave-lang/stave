import A64Safe.OutRow

set_option autoImplicit false

namespace A64Safe.OutRow

def found (l : String) : List String := ((rowText l).splitOn "\t").drop 1 |>.take 4

def copy_bad := "fn copy_bad w 2 p4@1 w 0 d10083ff 34000161 2a0103e2 d2800021 910003e4 d1001003 8b010880 b8617865 b81fc005 eb02003f 91000421 54ffff61 d2800021 52800000 910003e3 8b010862 b85fc042 b020000 91000421 f100243f 54ffff61 910083ff d65f03c0"
def copy_one := "fn copy_one w 2 p4@1 w 0 d10083ff a9007fff a9017fff 34000181 d2800022 910003e4 d1001003 8b020880 b8627865 b81fc005 2a0203e0 6b02003f 91000442 7a488802 54ffff29 d2800021 52800000 910003e3 8b010862 b85fc042 b020000 91000421 f100243f 54ffff61 910083ff d65f03c0"
def copy_ok := "fn copy_ok w 2 p4@1 w 0 d10083ff a9007fff a9017fff 34000181 d2800022 910003e4 d1001003 8b020880 b8627865 b81fc005 2a0203e0 6b02003f 91000442 7a478802 54ffff29 d2800021 52800000 910003e3 8b010862 b85fc042 b020000 91000421 f100243f 54ffff61 910083ff d65f03c0"
def unset_bad := "fn unset_bad w 2 p4@1 w 0 d10043ff 34000181 d2800022 910003e4 d1001000 8b020883 b8627805 b81fc065 2a0203e3 6b02003f 91000442 7a438862 54ffff29 b94003e1 b9400fe0 4a000020 910043ff d65f03c0"
def hist (mask : String) := s!"fn hist w 2 p1@1 w 0 d10103ff aa1f03e8 910003e9 b828693f 91001108 f101011f 54ffffa1 34000141 2a0103e8 910003e9 3840140a f1000508 {mask} b86a792b 1100056b b82a792b 54ffff41 b9400fe0 910103ff d65f03c0"

#guard found (hist "9240114a") == ["+0x34", "outside", "input", "hist.leaves"]
#guard found (hist "92400d4a") == ["", "outside", "part", "hist.outside"]
#guard found copy_bad == ["+0x20", "outside", "input", "copy_bad.leaves"]
#guard found copy_one == ["+0x24", "outside", "input", "copy_one.leaves"]
#guard found copy_ok == ["", "outside", "part", "copy_ok.outside"]
#guard found unset_bad == ["", "unwritten", "input", ""]

end A64Safe.OutRow
